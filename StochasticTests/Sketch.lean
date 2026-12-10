-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sketch.AMSInterval
public import Stochastic.Sampling.BitExecution

@[expose] public section

namespace StochasticTests.Sketch

open Stochastic

def data : List AMS.Key := [
  ⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩,
  ⟨1,by decide⟩,⟨1,by decide⟩,⟨4294967295,by decide⟩,
  ⟨4294967295,by decide⟩,⟨12345,by decide⟩]

def words : EntropyVector.Words 6 :=
  let values : Vector UInt64 6 := #v[5697289922173604375,6204490082765445028,0,0,42,7]
  fun i => values[i.val]

set_option maxRecDepth 8192 in
example : AMS.estimate 3 data words = 83/3 := by with_unfolding_all decide

set_option maxRecDepth 8192 in
example : (AMS.stream (AMS.keys 3 words) data).toList = [-5,3,-7] := by decide

example : AMS.interval (83/3) (1/2) = ⟨166/9,166/3⟩ := by with_unfolding_all decide

def early : BitProgram Nat 4 := .draw fun bit =>
  if bit then .pure 7 else (BitProgram.read 3).map EntropyBits.number

example : BitProgram.run early (fun _ => true) = (7,1) := by decide
example : BitProgram.run early (fun _ => false) = (0,4) := by decide

example : BitProgram.run (.pure 7 : BitProgram Nat 100) (fun _ => false) = (7,0) := by decide

end StochasticTests.Sketch
