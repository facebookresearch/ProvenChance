-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.CLI.Privacy.Core
public import Stochastic.CLI.Categorical
@[expose] public section

namespace Stochastic.CLI.Privacy

def run (args : List String) : IO UInt32 := do
  match args with
  | "dp-laplace" :: rest => runCommand rest
  | ["--help"] =>
      let status ← CLI.Categorical.run args
      IO.println usage
      return status
  | _ => CLI.Categorical.run args

end Stochastic.CLI.Privacy
