# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Controls for unambiguous source-level theorem counts."""

from source_theorems import commands
from verification import require


def source_theorems_tests() -> int:
    text = '''-- theorem in_comment : True := by trivial
/- nested /- theorem hidden : True := by trivial -/ comment -/
def quoted := "theorem in_string : True := by trivial"
@[simp] theorem first : True := by trivial
private lemma second : True := by trivial
@[simp,
  fun_prop]
protected theorem third : True := by trivial
'''
    result = commands(text)
    require([d["written_name"] for d in result] == ["first", "second", "third"],
            "source count included comments/strings or missed attributes")
    require([d["explicitly_private"] for d in result] == [False, True, False],
            "source private modifiers were misreported")
    for text in ("def quoted := `(command| theorem fake : True := by trivial)",
                 "set_option unknown true in theorem unrecognized : True := by trivial"):
        try:
            commands(text)
        except RuntimeError:
            pass
        else:
            raise RuntimeError("ambiguous source theorem grammar was counted without a parser")
    print("SOURCE THEOREM CONTROLS: comments/strings excluded; attributes and private commands counted; ambiguous grammar rejected")
    return 4


if __name__ == "__main__":
    source_theorems_tests()
