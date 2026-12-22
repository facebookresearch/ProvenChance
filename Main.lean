-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.CLI.Privacy

@[expose] public section

def main (args : List String) : IO UInt32 := Stochastic.CLI.Privacy.run args
