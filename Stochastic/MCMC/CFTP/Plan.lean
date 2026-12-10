-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.KernelExecution
@[expose] public section

namespace Stochastic.CFTP

/-- A resource-bounded native kernel with an exact stationarity certificate
and a checked positive one-step coalescence probability. -/
structure Plan (N L : Nat) where
  kernel : Kernel N L
  initial : Speculative.Mass N
  positive : 0 < N
  fuel : Nat
  budget : Nat
  stateLimit : N ≤ 256
  choiceLimit : L ≤ 4096
  checkLimit : N*N*L ≤ 1048576
  fuelLimit : fuel ≤ 4096
  budgetLimit : budget ≤ 4096
  bitLimit : bitBudget fuel budget ≤ 262144
  stationary : StationaryCertificate kernel initial
  coalescence : kernel.failureMass positive < 1

/-- Profile and exact-kernel checks finish before any entropy is requested.
Invalid kernels are rejected without repairing their stationary distribution. -/
def prepare {N L : Nat} (choices : Vector ℚ L) (images : Vector (StateMap N) L)
    (initial : Vector ℚ N) (fuel budget : Nat) : Option (Plan N L) :=
  if hn : 0 < N then
    if hp : N ≤ 256 ∧ L ≤ 4096 ∧ N*N*L ≤ 1048576 ∧ fuel ≤ 4096 ∧ budget ≤ 4096 ∧
        bitBudget fuel budget ≤ 262144 then
      match CategoricalDigits.RationalWeights.prepare choices,
          CategoricalDigits.RationalWeights.prepare initial with
      | some choiceData,some initialData =>
        let kernel : Kernel N L := ⟨Speculative.Mass.ofRational choiceData,images⟩
        let initialMass := Speculative.Mass.ofRational initialData
        match kernel.checkStationary initialMass with
        | none => none
        | some certificate =>
          if hq : kernel.failureMass hn < 1 then
            some ⟨kernel,initialMass,hn,fuel,budget,hp.1,hp.2.1,hp.2.2.1,
              hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2,certificate,hq⟩
          else none
      | _,_ => none
    else none
  else none

def Plan.sampler {N L : Nat} (plan : Plan N L) :
    BitProgram (Option (Fin N)) (bitBudget plan.fuel plan.budget) :=
  plan.kernel.bitSampler plan.positive plan.fuel plan.budget

def Plan.fromSource {N L : Nat} (plan : Plan N L) (reader : USize → IO ByteArray)
    (buffer : BitProgram.Buffer := {}) : IO ((Option (Fin N) × Nat) × BitProgram.Buffer) :=
  BitProgram.executeFromSource plan.sampler reader buffer

def Plan.words {N L : Nat} (plan : Plan N L) : Nat :=
  (bitBudget plan.fuel plan.budget+63)/64

theorem Plan.word_capacity {N L : Nat} (plan : Plan N L) :
    bitBudget plan.fuel plan.budget ≤ plan.words*64 := by
  unfold Plan.words
  omega

theorem Plan.word_limit {N L : Nat} (plan : Plan N L) : plan.words ≤ 4096 := by
  have h := plan.bitLimit
  unfold Plan.words
  omega

def Plan.fromWords {N L : Nat} (plan : Plan N L) (words : EntropyVector.Words plan.words) :
    Option (Fin N) × Nat := BitProgram.fromWords plan.sampler plan.word_capacity words

/-- An executable rational error budget for the same stored kernel and fuel. -/
def Plan.errorBound {N L : Nat} (plan : Plan N L) : ℚ :=
  min 1 ((plan.budget : ℚ)*((L-1 : Nat) : ℚ)/(2^plan.fuel : ℚ)+
    (plan.kernel.failureMass plan.positive)^plan.budget)

end Stochastic.CFTP
