#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Negative regressions for source scanning, coverage, and evidence freshness."""

from pathlib import Path
import hashlib
import copy
import json
import shutil
import tempfile
import unittest
import subprocess
from unittest.mock import patch
from types import SimpleNamespace

import execution
import nanoda
import verification
from checkers import verify_checker_files
from docs import rewrite_html_sources, rewrite_json_sources
from contracts import compare_frozen_snapshot
from docker import copy_snapshot_file
from research_witness import bit_query_cost_control


HEADER = "-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.\n"


class GeneratedExecutionOwnershipTests(unittest.TestCase):
    """Exercise ownership and freshness checks around the real orchestration.

    The external compilers are replaced by deterministic files so each
    regression isolates a lost ownership root or a changed checked artifact.
    Actual Lean/kernel executions remain mandatory in the release gate.
    """

    def exercise(self, *, missing_helper=False, mutation=None):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            work = root/"proofs"
            work.mkdir()
            (root/"bin").mkdir()
            (root/"bin/leanchecker-paranoid").write_bytes(b"fixture-checker")
            exporter = root/".lake/build/bin/stochastic_export"
            exporter.parent.mkdir(parents=True)
            exporter.write_bytes(b"fixture-exporter")
            sources = {"OwnedHelper": HEADER+"theorem helper : True := True.intro\n",
                       "OwnedRoot": HEADER+"import OwnedHelper\ntheorem root : True := helper\n"}
            calls = []
            export_path = work/"ownership.execution.ndjson"

            def command(args, **kwargs):
                calls.append(args)
                if args[:3] == ["lake", "env", "printenv"]:
                    return SimpleNamespace(returncode=0, stdout="fixture-search-path\n", stderr="")
                if "-o" in args:
                    olean = Path(args[args.index("-o")+1])
                    for suffix in ["", ".private", ".server"]:
                        Path(str(olean)+suffix).write_bytes((olean.stem+suffix).encode())
                elif Path(args[0]).name == "stochastic_export":
                    if args[1] == "--compare":
                        Path(args[3]).write_text(json.dumps({"passed": True, "topological_graph_checked": True,
                            "source_expression_provenance_checked": True,
                            "separate_export_expression_provenance_checked": True, "owned_declarations": 2}))
                    else:
                        modules = ["OwnedRoot"] if missing_helper else args[2:]
                        Path(args[1]).write_text(json.dumps({"modules": modules}))
                        kwargs["stdout"].write(b"checked export\n")
                if not kwargs.get("success", True):
                    if mutation == "checker_receipt":
                        (work/"ownership-execution-proof.nanoda.receipt.json").write_text('{"exit_code": 1}')
                    return SimpleNamespace(returncode=1, stdout="Tactic `decide` proved that the proposition\n  1 = 2\nis false\n", stderr="")
                return SimpleNamespace(returncode=0, stdout="", stderr="")

            def kernel(*_args):
                for suffix, contents in (("json", '{"fixture": "configuration"}'),
                                         ("log", "fixture checker output"),
                                         ("receipt.json", '{"exit_code": 0}')):
                    (work/f"ownership-execution-proof.nanoda.{suffix}").write_text(contents)
                if mutation == "source":
                    (work/"OwnedHelper.lean").write_text(sources["OwnedHelper"]+"-- changed\n")
                elif mutation == "private":
                    (work/"OwnedHelper.olean.private").write_bytes(b"changed private declaration")
                elif mutation == "compiled_archive_private":
                    (work/"ownership.execution.OwnedHelper.olean.private").write_bytes(b"changed archived private declaration")
                elif mutation == "export":
                    with export_path.open("ab") as stream:
                        stream.write(b"changed export\n")
                elif mutation == "archive":
                    (work/"ownership.execution.OwnedHelper.lean").write_text(sources["OwnedHelper"]+"-- changed\n")
                elif mutation == "inventory":
                    (work/"ownership.execution.inventory.json").write_text('{"modules": ["OwnedRoot"]}')
                elif mutation == "correspondence":
                    (work/"ownership.execution.correspondence.json").write_text('{"passed": false}')
                elif mutation == "exporter":
                    exporter.write_bytes(b"substituted fixture exporter")

            with patch.object(execution, "WORK", work), patch.object(execution, "ROOT", root), \
                    patch.object(verification, "ROOT", root), patch.object(execution, "run", side_effect=command), \
                    patch.object(execution, "toolchain_prefix", return_value=root), \
                    patch.object(execution, "verify_nanoda_binary", return_value=(root, {"pin": "unchanged"})), \
                    patch.object(execution, "coverage", return_value={"logical_declarations": 2}), \
                    patch.object(execution, "check_kernel", side_effect=kernel):
                record = execution.certify_sources(sources, "OwnedRoot", "ownership",
                    {"altered_output": HEADER+"theorem wrong : False := by decide\n",
                     "altered_source_words": HEADER+"theorem wrong : False := by decide\n"})
            return record, calls

    def test_every_generated_helper_is_an_ownership_root(self):
        record, calls = self.exercise()
        exports = [args for args in calls if Path(args[0]).name == "stochastic_export"]
        self.assertEqual(len(exports), 2)
        self.assertTrue(all(args[-2:] == ["OwnedHelper", "OwnedRoot"] for args in exports))
        self.assertEqual(set(record["generated_module_sources_sha256"]), {"OwnedHelper", "OwnedRoot"})
        self.assertEqual(len(record["compiled_module_parts_sha256"]), 6)
        self.assertIn("OwnedHelper.olean.private", record["compiled_module_parts_sha256"])
        self.assertEqual(set(record["compiled_module_part_evidence"]), set(record["compiled_module_parts_sha256"]))
        self.assertEqual(record["compiled_module_part_evidence"]["OwnedHelper.olean.private"]["sha256"],
                         record["compiled_module_parts_sha256"]["OwnedHelper.olean.private"])

    def test_changed_archived_private_declarations_are_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "archived compiled execution module changed"):
            self.exercise(mutation="compiled_archive_private")

    def test_changed_checker_receipt_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "checker binary or evidence changed"):
            self.exercise(mutation="checker_receipt")

    def test_evidence_label_cannot_escape_its_directory(self):
        with self.assertRaisesRegex(RuntimeError, "invalid execution evidence label"):
            execution.certify_sources({"Root": HEADER}, "Root", "../escape", {})

    def test_missing_imported_helper_ownership_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "helper module ownership is incomplete"):
            self.exercise(missing_helper=True)

    def test_changed_helper_source_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "source changed during checking"):
            self.exercise(mutation="source")

    def test_changed_helper_private_declarations_are_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "module or export changed during checking"):
            self.exercise(mutation="private")

    def test_changed_execution_export_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "module or export changed during checking"):
            self.exercise(mutation="export")

    def test_changed_archived_helper_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "archived execution proof source changed"):
            self.exercise(mutation="archive")

    def test_changed_ownership_evidence_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "ownership or correspondence evidence changed"):
            self.exercise(mutation="inventory")

    def test_changed_exporter_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "exporter changed"):
            self.exercise(mutation="exporter")

    def test_changed_correspondence_evidence_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "ownership or correspondence evidence changed"):
            self.exercise(mutation="correspondence")

    def test_execution_root_must_be_last(self):
        with self.assertRaisesRegex(RuntimeError, "final generated module"):
            execution.certify_sources({"Root": HEADER, "Helper": HEADER}, "Root", "ownership", {})

    def test_invalid_module_name_is_rejected_before_writing(self):
        with self.assertRaisesRegex(RuntimeError, "invalid generated module name"):
            execution.certify_sources({"../Escape": HEADER}, "../Escape", "ownership", {})

    def test_unrelated_negative_compile_errors_do_not_count_as_tampering(self):
        for diagnostic in ["Application type mismatch", "Unknown constant `Missing.helper`",
                           "Tactic `decide` failed to reduce", "Expected type must not contain free variables",
                           "maximum recursion depth has been reached", "unexpected token"]:
            with self.subTest(diagnostic=diagnostic):
                self.assertFalse(execution.false_claim_diagnostic(diagnostic, "altered_output"))
                self.assertFalse(execution.false_claim_diagnostic(diagnostic+"\nTactic `rfl` failed", "altered_output"))

    def test_false_equalities_and_statistical_false_goals_are_recognized(self):
        self.assertTrue(execution.false_claim_diagnostic("Tactic `rfl` failed", "altered_output"))
        self.assertTrue(execution.false_claim_diagnostic("Tactic `decide` proved that the proposition 1 = 2 is false", "altered_source_words"))
        self.assertTrue(execution.false_claim_diagnostic("unsolved goals\n⊢ False", "altered_statistical_bound"))
        self.assertFalse(execution.false_claim_diagnostic("type mismatch", "altered_output"))


class BitQueryCostControlTests(unittest.TestCase):
    """The three IEEE query-cost controls must fail at false arithmetic."""

    def test_ieee_cost_corruptions_are_actual_false_claims(self):
        with tempfile.TemporaryDirectory(prefix="bit-cost-control-", dir=verification.ROOT/".lake") as directory:
            for algorithm, count in [("ieee-prefix", 1074), ("ieee-down", 1074), ("ieee-nearest", 1075)]:
                with self.subTest(algorithm=algorithm):
                    report = {"algorithm": algorithm, "source_words": ["0"]*17,
                              "query_budget": count, "query_count": count, "consumed_words": 17,
                              "buffer": {"offset": count % 64, "word_bits": "0"},
                              "output": {"float_bits": "0"}}
                    source = Path(directory)/"ForgedCount.lean"
                    source.write_text(bit_query_cost_control(report, "BitCountRegression"))
                    result = subprocess.run(["lake", "env", "lean", "--threads=1",
                        "-DautoImplicit=false", "-DwarningAsError=true", str(source)],
                        cwd=verification.ROOT, text=True, capture_output=True, timeout=60)
                    diagnostic = result.stdout+result.stderr
                    self.assertNotEqual(result.returncode, 0, diagnostic)
                    self.assertTrue(execution.false_claim_diagnostic(diagnostic, "altered_query_cost"), diagnostic)
                    self.assertEqual(diagnostic.count("error:"), 1, diagnostic)
                    self.assertNotIn("Type mismatch", diagnostic)
                    self.assertNotIn("'change' tactic failed", diagnostic)


class SourceAuditTests(unittest.TestCase):
    def test_api_source_links_preserve_protocol_and_code_examples(self):
        uri = "file:///actual/Source.lean"
        example = 'Convert to "file:///encodedpath"; strip the file:// prefix.'
        seen = []
        def rewrite(source):
            self.assertEqual(source, uri)
            seen.append(source)
            return "../source/Source.lean.html"
        code = '<code>&lt;a href="file:///encodedpath"&gt;</code>'
        text = '<p>' + example + '</p>' + code + '<a href="' + uri + '">source</a>'
        changed = rewrite_html_sources(text, rewrite)
        self.assertIn(example, changed)
        self.assertIn(code, changed)
        self.assertIn('href="../source/Source.lean.html"', changed)
        self.assertEqual(seen, [uri])
        value = {"info": {"sourceLink": uri, "doc": example}, "header": code}
        changed_json = rewrite_json_sources(value, rewrite)
        self.assertEqual(changed_json["info"]["doc"], example)
        self.assertEqual(changed_json["header"], code)
        self.assertEqual(changed_json["info"]["sourceLink"], "../source/Source.lean.html")

    def test_import_all_modifier_preserves_dependency_roots(self):
        code = verification.lean_code('public import all Mathlib.Data.Nat.Basic\n'
                                      'meta import Lean\nimport Foo.Bar Baz\n'
                                      '-- import all Hidden\n'
                                      'def text := "import all Hidden"\n')
        self.assertEqual(verification.lean_imports(code),
                         ['Mathlib.Data.Nat.Basic', 'Lean', 'Foo.Bar', 'Baz'])

    def test_dependency_commit_and_source_modifications_are_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            def git(*args):
                return subprocess.check_output(["git", "-C", str(root), *args], text=True,
                                               stderr=subprocess.DEVNULL).strip()
            git("init", "-q")
            (root / "Sample.lean").write_text(HEADER + "def sample := 1\n")
            git("add", "Sample.lean")
            git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                "commit", "-qm", "Fixture")
            revision = git("rev-parse", "HEAD")
            verification.dependency_checkout(root, revision)
            with self.assertRaisesRegex(RuntimeError, "pinned commit"):
                verification.dependency_checkout(root, "0" * 40)
            (root / "Sample.lean").write_text(HEADER + "def sample := 2\n")
            with self.assertRaisesRegex(RuntimeError, "modified"):
                verification.dependency_checkout(root, revision)
            git("checkout", "--", "Sample.lean")
            (root / "Untracked.lean").write_text(HEADER + "def hidden := 0\n")
            with self.assertRaisesRegex(RuntimeError, "untracked"):
                verification.dependency_checkout(root, revision)

    def test_character_quotes_do_not_hide_forbidden_declarations(self):
        samples = ["def quotation : Char := '\"'\n", r"def escaped : Char := '\"'" + "\n",
                   r"def slash : Char := '\\'" + "\n", "def f' : Nat := 1\n"]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "Probe.lean"
            original_root = verification.ROOT
            verification.ROOT = Path(directory)
            try:
                for sample in samples:
                    for token in ["axiom", "extern", "native_decide", "unsafe", "partial"]:
                        with self.subTest(sample=sample, token=token):
                            path.write_text(HEADER + sample + token + " hidden : True\n")
                            with self.assertRaisesRegex(RuntimeError, "forbidden proof token"):
                                verification.audit_lean_source(path)
                    path.write_text(HEADER + sample)
                    verification.audit_lean_source(path)
            finally:
                verification.ROOT = original_root

    def test_modified_checker_binary_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            prefix = Path(directory)
            (prefix / "bin").mkdir()
            binaries = {}
            for name in ["nanoda_bin", "leanchecker-paranoid"]:
                data = (name + " official fixture").encode()
                (prefix / "bin" / name).write_bytes(data)
                binaries[name] = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
            lock = {"schema_version": 1, "lean_version": "4.36.0",
                    "lean_commit": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9",
                    "nanoda_version": "nanoda_bin 0.4.17",
                    "platforms": {"Fixture": {"archive": {}, "binaries": binaries}}}
            verify_checker_files(prefix, lock, "Fixture")
            for name in binaries:
                path = prefix / "bin" / name
                original = path.read_bytes()
                path.write_bytes(b"X" + original[1:])
                with self.assertRaisesRegex(RuntimeError, "official pin"):
                    verify_checker_files(prefix, lock, "Fixture")
                path.write_bytes(original)

    def test_comments_and_strings_do_not_create_false_tokens(self):
        code = verification.lean_code('def label := "axiom \\\" extern"\n'
                                      '/- outer /- sorry -/ unsafe -/\n-- partial\ndef x := 1\n')
        self.assertNotIn("axiom", code)
        self.assertNotIn("sorry", code)
        self.assertIn("def x := 1", code)

    def test_only_top_level_build_directories_are_excluded(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            names = ["dist/Hidden.lean", ".lake/Hidden.lean", "Nested/dist/Visible.lean",
                     "Nested/.scratch/Visible.lean", "Ordinary.lean"]
            for name in names:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(HEADER)
            original_root = verification.ROOT
            verification.ROOT = root
            try:
                found = {p.relative_to(root).as_posix() for p in verification.project_sources()}
            finally:
                verification.ROOT = original_root
            self.assertEqual(found, {"Nested/dist/Visible.lean", "Nested/.scratch/Visible.lean",
                                     "Ordinary.lean"})

    def test_documentation_does_not_invalidate_code_evidence(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Probe.lean").write_text(HEADER + "def x := 1\n")
            (root / "README.md").write_text("First draft\n")
            original_root = verification.ROOT
            verification.ROOT = root
            try:
                initial = verification.source_fingerprint()
                (root / "README.md").write_text("Corrected documentation\n")
                self.assertEqual(initial, verification.source_fingerprint())
                (root / "Probe.lean").write_text(HEADER + "def x := 2\n")
                self.assertNotEqual(initial, verification.source_fingerprint())
            finally:
                verification.ROOT = original_root


class IndependentCheckerPackageTests(unittest.TestCase):
    def setUp(self):
        executable_work = verification.ROOT / ".lake"
        executable_work.mkdir(parents=True, exist_ok=True)
        self.directory = tempfile.TemporaryDirectory(prefix="checker-package-", dir=executable_work)
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        (self.root / "scripts").mkdir()
        shutil.copytree(verification.ROOT / "tools/nanoda", self.root / "tools/nanoda")
        self.pin_path = self.root / "scripts/nanoda-source.json"
        shutil.copyfile(verification.ROOT / "scripts/nanoda-source.json", self.pin_path)
        self.pins = json.loads(self.pin_path.read_text())
        self.key = nanoda.platform_key()
        self.artifact = self.pins["platforms"][self.key]
        self.root_patch = patch.object(nanoda, "ROOT", self.root)
        self.root_patch.start()
        self.addCleanup(self.root_patch.stop)

    def save_pins(self):
        self.pin_path.write_text(json.dumps(self.pins))

    def test_real_packaged_binary_identifies_pinned_version(self):
        binary, record = nanoda.verify_binary()
        self.assertEqual(record["version"], nanoda.VERSION)

    def test_docker_snapshot_keeps_pinned_checker_executable(self):
        binary, record = nanoda.verify_binary()
        copied = self.root / "snapshot-checker"
        copy_snapshot_file(binary, copied)
        self.assertEqual(verification.sha256(copied), record["binary"]["sha256"])
        identified = subprocess.run([str(copied), "--help"], capture_output=True, text=True, timeout=30)
        self.assertEqual(identified.returncode, 0)
        self.assertEqual(identified.stdout.splitlines()[0].strip(), nanoda.VERSION)
        self.assertEqual(binary, self.root / self.artifact["path"])

    def test_altered_binary_is_rejected_before_execution(self):
        binary = self.root / self.artifact["path"]
        content = bytearray(binary.read_bytes())
        content[-1] ^= 1
        binary.write_bytes(content)
        with patch.object(nanoda.subprocess, "run") as execute:
            with self.assertRaisesRegex(RuntimeError, "binary differs"):
                nanoda.verify_binary()
            execute.assert_not_called()

    def test_altered_source_archive_is_rejected(self):
        archive = self.root / self.pins["source"]["path"]
        content = bytearray(archive.read_bytes())
        content[-1] ^= 1
        archive.write_bytes(content)
        with self.assertRaisesRegex(RuntimeError, "source archive differs"):
            nanoda.verify_binary()

    def test_repinning_source_or_dependency_lock_is_rejected(self):
        for section, name in ((self.pins["source"], "sha256"), (self.pins, "cargo_lock_sha256")):
            original = section[name]
            section[name] = "0" * 64
            self.save_pins()
            with self.assertRaisesRegex(RuntimeError, "source or dependency pin was changed"):
                nanoda.verify_binary()
            section[name] = original

    def test_altered_build_provenance_is_rejected_even_after_resource_repin(self):
        path = self.root / self.artifact["build_record"]
        receipt = json.loads(path.read_text())
        receipt["source_commit"] = "0" * 40
        path.write_text(json.dumps(receipt))
        self.pins["resources"][self.artifact["build_record"]] = {
            "bytes": path.stat().st_size, "sha256": verification.sha256(path)}
        self.save_pins()
        with self.assertRaisesRegex(RuntimeError, "build provenance differs"):
            nanoda.verify_binary()

    def test_symlinked_binary_directory_is_rejected(self):
        directory = (self.root / self.artifact["path"]).parent
        moved = directory.with_name(directory.name + "-moved")
        directory.rename(moved)
        directory.symlink_to(moved, target_is_directory=True)
        with self.assertRaisesRegex(RuntimeError, "symlink component"):
            nanoda.verify_binary()

    def test_missing_notices_are_rejected(self):
        self.pins["resources"].pop("tools/nanoda/RUST_NOTICES.txt")
        self.save_pins()
        with self.assertRaisesRegex(RuntimeError, "redistribution notices are missing"):
            nanoda.verify_binary()

    def test_unsupported_platform_has_no_checker_fallback(self):
        with patch.object(nanoda, "platform_key", return_value="Unsupported-test"):
            with self.assertRaisesRegex(RuntimeError, "not pinned for Unsupported-test"):
                nanoda.verify_binary()


class FrozenBinderMetadataTests(unittest.TestCase):
    """The pinned matcher conversion must never hide a semantic/API change."""

    def snapshots(self):
        expected = json.loads((verification.ROOT / "scripts/contracts-native-laws.json").read_text())["snapshot"]
        actual = copy.deepcopy(expected)
        actual["expressions"][2938]["forallE"]["binderInfo"] = "implicit"
        actual["expressions"][2957]["lam"]["binderInfo"] = "implicit"
        return actual, expected

    def compare(self, actual, expected):
        return compare_frozen_snapshot(actual, expected, "contracts-native-laws.json")

    def test_identical_contract_needs_no_conversion(self):
        _, expected = self.snapshots()
        self.assertEqual(self.compare(expected, expected), [])

    def test_only_pinned_matcher_metadata_is_accepted(self):
        actual, expected = self.snapshots()
        evidence = self.compare(actual, expected)
        self.assertEqual(len(evidence), 2)
        self.assertTrue(all(item["proof_module"] == "Stochastic.Verification.BinderMetadata"
                            for item in evidence))

    def test_changed_integer_is_rejected(self):
        actual, expected = self.snapshots()
        node = next(node for node in actual["expressions"] if "natVal" in node)
        node["natVal"] = str(int(node["natVal"]) + 1)
        with self.assertRaisesRegex(RuntimeError, "source contract changed"):
            self.compare(actual, expected)

    def test_public_headline_binder_change_is_rejected(self):
        actual, expected = self.snapshots()
        headline = expected["headlines"][0]
        declaration = next(d for d in actual["declarations"] if
            ".".join(str(p.get("str", p.get("num"))) for p in d["name"]) == headline)
        index = declaration["type"]
        while actual["expressions"][index]["forallE"]["binderInfo"] != "default":
            index = actual["expressions"][index]["forallE"]["body"]
        self.assertNotIn(index, (2938, 2957))
        actual["expressions"][index]["forallE"]["binderInfo"] = "implicit"
        with self.assertRaisesRegex(RuntimeError, "source contract changed"):
            self.compare(actual, expected)

    def test_unrecognized_matcher_annotation_is_rejected(self):
        actual, expected = self.snapshots()
        actual["expressions"][2938]["forallE"]["binderInfo"] = "instImplicit"
        with self.assertRaisesRegex(RuntimeError, "source contract changed"):
            self.compare(actual, expected)

    def test_different_baseline_has_no_exception(self):
        actual, expected = self.snapshots()
        expected["headlines"] = expected["headlines"] + ["Different.headline"]
        actual["headlines"] = actual["headlines"] + ["Different.headline"]
        with self.assertRaisesRegex(RuntimeError, "source contract changed"):
            self.compare(actual, expected)

    def test_changed_model_body_is_rejected(self):
        actual, expected = self.snapshots()
        declaration = next(d for d in actual["declarations"] if "body" in d)
        declaration["body"] += 1
        with self.assertRaisesRegex(RuntimeError, "source contract changed"):
            self.compare(actual, expected)


if __name__ == "__main__":
    unittest.main()
