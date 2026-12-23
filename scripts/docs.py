#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Generate pinned doc-gen4 API pages, with portable source links."""

from __future__ import annotations

import argparse
import html
from html.parser import HTMLParser
import json
import os
from pathlib import Path
import re
import shutil
from typing import Callable
from urllib.parse import quote, unquote, urlparse

from verification import ROOT, ENV, dependency_checkout, process, project_sources, require, source_fingerprint

DOCGEN_REV = "b3ed25bf7905565f793c47f2a13737d742d96f14"
PROJECT = ROOT / ".lake/docs-project"
LOCK = ROOT / "scripts/docgen-lock.json"
CONFIG = '''name = "provenchance-docbuild"
version = "0.1.0"
reservoir = false
packagesDir = "../packages"

[[require]]
name = "doc-gen4"
scope = "leanprover"
git = "https://github.com/leanprover/doc-gen4.git"
rev = "b3ed25bf7905565f793c47f2a13737d742d96f14"

[[require]]
name = "provenchance"
path = "../.."
'''


def prepare() -> dict:
    lock = json.loads(LOCK.read_text())
    packages = {package["name"].strip("«»"): package for package in lock["packages"]}
    require(packages["doc-gen4"]["rev"] == DOCGEN_REV, "doc-gen4 revision changed")
    root = json.loads((ROOT / "lake-manifest.json").read_text())
    for package in root["packages"]:
        require(packages[package["name"].strip("«»")]["rev"] == package["rev"],
                f"documentation lock disagrees with project pin: {package['name']}")
    PROJECT.mkdir(parents=True, exist_ok=True)
    (PROJECT / "lakefile.toml").write_text(CONFIG)
    (PROJECT / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
    (PROJECT / "lake-manifest.json").write_bytes(LOCK.read_bytes())
    return packages


def source_page(source: Path, destination: Path) -> None:
    lines = source.read_text().splitlines()
    destination.parent.mkdir(parents=True, exist_ok=True)
    title = html.escape(source.relative_to(ROOT).as_posix())
    contents = "\n".join(f'<span id="L{i}"><a href="#L{i}">{i:5}</a> {html.escape(line)}</span>'
                         for i, line in enumerate(lines, 1))
    destination.write_text(f'<!doctype html><html lang="en"><meta charset="utf-8"><title>{title}</title>'
                          '<style>body{font-family:monospace}pre{white-space:pre-wrap}'
                          'a{color:#666;text-decoration:none}span:target{background:#ffecb5}</style>'
                          f'<h1>{title}</h1><pre>{contents}</pre></html>\n')


def rewrite_html_sources(text: str, rewrite: Callable[[str], str]) -> str:
    """Rewrite actual link attributes, preserving literal URI/code examples."""
    if "file://" not in text:
        return text
    offsets = [0, *[match.end() for match in re.finditer("\n", text)]]
    replacements = []
    attribute = re.compile(r'''(?P<prefix>\shref\s*=\s*)(?:"(?P<double>[^"]*)"|'(?P<single>[^']*)'|(?P<bare>[^\s>]+))''')

    class Links(HTMLParser):
        def handle_starttag(self, tag, attrs):
            if not any(name == "href" and value is not None and value.startswith("file://")
                       for name, value in attrs):
                return
            raw = self.get_starttag_text()

            def replace(match):
                kind = next(k for k in ("double", "single", "bare") if match.group(k) is not None)
                uri = html.unescape(match.group(kind))
                if not uri.startswith("file://"):
                    return match.group()
                quote_char = "'" if kind == "single" else '"'
                return match.group("prefix") + quote_char + html.escape(rewrite(uri), quote=True) + quote_char

            changed = attribute.sub(replace, raw)
            require(changed != raw, "API local source href was not rewritten")
            line, column = self.getpos()
            start = offsets[line - 1] + column
            replacements.append((start, start + len(raw), changed))

        handle_startendtag = handle_starttag

    parser = Links(convert_charrefs=False)
    parser.feed(text)
    parser.close()
    parts = []
    cursor = 0
    for start, end, replacement in replacements:
        parts.extend((text[cursor:start], replacement))
        cursor = end
    parts.append(text[cursor:])
    return "".join(parts)


def rewrite_json_sources(value, rewrite: Callable[[str], str]):
    """doc-gen4 stores sourceLink separately from its Markdown docstrings."""
    if isinstance(value, list):
        return [rewrite_json_sources(item, rewrite) for item in value]
    if isinstance(value, dict):
        result = {}
        for key, item in value.items():
            if key == "sourceLink" and isinstance(item, str) and item.startswith("file://"):
                result[key] = rewrite(item)
            elif key == "header" and isinstance(item, str):
                result[key] = rewrite_html_sources(item, rewrite)
            else:
                result[key] = rewrite_json_sources(item, rewrite)
        return result
    return value


def portable_sources(output: Path, packages: dict) -> int:
    links = 0
    resolved_links = {}
    local_pages: set[Path] = set()
    dependencies = [(ROOT / ".lake/packages" / name, package)
                    for name, package in packages.items() if package["type"] == "git"]
    prefix = process(["lake", "env", "lean", "--print-prefix"], quiet=True)
    require(prefix.returncode == 0, "cannot locate Lean source for API links")
    dependencies.append((Path(prefix.stdout.strip()) / "src/lean",
                         {"url": "https://github.com/leanprover/lean4",
                          "rev": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"}))
    for source in project_sources():
        source_page(source, output / "source" / (source.relative_to(ROOT).as_posix() + ".html"))
        local_pages.add(source)

    for page in sorted(output.rglob("*")):
        # This pinned doc-gen4 stores JSON search/module metadata in .bmp files.
        json_data = page.suffix == ".json" or (page.suffix == ".bmp" and
            (page.name.startswith("declaration-data") or page.name == "header-data.bmp"))
        if page.suffix not in {".html", ".js"} and not json_data:
            continue
        text = page.read_text()

        def rewrite(uri: str) -> str:
            nonlocal links
            links += 1
            key = (uri, page.parent)
            if key in resolved_links:
                return resolved_links[key]
            parsed = urlparse(uri)
            source = Path(unquote(parsed.path)).resolve()
            fragment = ("#" + parsed.fragment) if parsed.fragment else ""
            require(source.is_file() and source.suffix == ".lean", f"invalid API source link: {uri}")
            for directory, package in dependencies:
                if source.is_relative_to(directory.resolve()):
                    path = source.relative_to(directory.resolve()).as_posix()
                    url = package["url"].removesuffix(".git")
                    require(url.startswith("https://github.com/"), "unsupported dependency source URL")
                    result = f"{url}/blob/{package['rev']}/{quote(path)}{fragment}"
                    resolved_links[key] = result
                    return result
            require(source.is_relative_to(ROOT) and not source.is_relative_to(ROOT / ".lake"),
                    f"unrecognized local API source: {uri}")
            target = output / "source" / (source.relative_to(ROOT).as_posix() + ".html")
            if source not in local_pages:
                source_page(source, target)
                local_pages.add(source)
            if re.fullmatch(r"L\d+-L\d+", parsed.fragment):
                fragment = "#" + parsed.fragment.split("-", 1)[0]
            result = quote(os.path.relpath(target, page.parent)) + fragment
            resolved_links[key] = result
            return result

        if json_data:
            original = json.loads(text)
            changed = rewrite_json_sources(original, rewrite)
            sanitized = json.dumps(changed, ensure_ascii=False) if changed != original else text
        elif page.suffix == ".html":
            sanitized = rewrite_html_sources(text, rewrite)
        else:
            sanitized = text
        require(str(ROOT) not in sanitized and "/Users/" not in sanitized and "/home/" not in sanitized,
                f"absolute host path remained in API output: {page}")
        if sanitized != text:
            page.write_text(sanitized)
    require(links > 0 and (output / "source/ProvenChance.lean.html").is_file(),
            "documentation did not produce portable project source links")
    return links


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--serve", action="store_true", help="serve generated API pages on localhost:8000")
    args = parser.parse_args()
    fingerprint = source_fingerprint()
    packages = prepare()
    result = process(["lake", "-d", str(PROJECT), "build", "ProvenChance:docs"],
                     timeout=14400, env={**ENV, "DOCGEN_SRC": "file"})
    if result.stdout:
        print(result.stdout, end="", flush=True)
    require(result.returncode == 0, f"API documentation build failed:\n{result.stderr[-5000:]}")
    for name, package in packages.items():
        if package["type"] == "git":
            dependency_checkout(ROOT / ".lake/packages" / name, package["rev"])
    require(fingerprint == source_fingerprint(), "project sources changed during API generation")
    generated = PROJECT / ".lake/build/doc"
    require((generated / "index.html").is_file(), "missing generated API index")
    staging = ROOT / ".lake/api-staging"
    if staging.exists():
        shutil.rmtree(staging)
    shutil.copytree(generated, staging)
    links = portable_sources(staging, packages)
    for module in [ROOT / "ProvenChance.lean", *sorted((ROOT / "Stochastic").rglob("*.lean"))]:
        require((staging / module.relative_to(ROOT).with_suffix(".html")).is_file(),
                f"missing public module API page: {module.relative_to(ROOT)}")
    require(fingerprint == source_fingerprint(), "project sources changed during API source-page generation")
    destination = ROOT / "docs/api"
    if destination.exists():
        shutil.rmtree(destination)
    staging.replace(destination)
    print(f"API DOCUMENTATION: {links} portable source links; {destination / 'index.html'}", flush=True)
    if args.serve:
        from functools import partial
        from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
        print("Serving http://127.0.0.1:8000/ (Ctrl-C to stop)", flush=True)
        ThreadingHTTPServer(("127.0.0.1", 8000), partial(SimpleHTTPRequestHandler,
                                                      directory=str(destination))).serve_forever()


if __name__ == "__main__":
    main()
