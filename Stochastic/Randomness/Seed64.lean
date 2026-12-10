-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.SplitMix
public import Mathlib.Tactic.Primality

@[expose] public section

namespace Stochastic.Seed64

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- A shared predicate keeps theorem statements independent of generated
match-helper names. -/
def supported {β : Type*} (event : β → Prop) (value : Option β) : Prop :=
  value.elim False event

/-- Resolve a decoded seed with an explicit total fallback. The decoder remains
an argument, including in the equational and projection theorems. -/
def resolve {α β : Type*} (fallback : α) (run : β → α) (decoded : Option β) : α :=
  decoded.elim fallback run

theorem resolve_none {α β : Type*} (fallback : α) (run : β → α)
    (decoded : Option β) (h : decoded = none) : resolve fallback run decoded = fallback := by
  rw [h]
  rfl

theorem resolve_some {α β : Type*} (fallback : α) (run : β → α)
    (decoded : Option β) (value : β) (h : decoded = some value) :
    resolve fallback run decoded = run value := by
  rw [h]
  rfl

theorem resolve_map {α β γ : Type*} (f : α → γ) (fallback : α) (run : β → α)
    (decoded : Option β) :
    f (resolve fallback run decoded) = resolve (f fallback) (fun value => f (run value)) decoded := by
  cases decoded <;> rfl

theorem resolve_congr {α β : Type*} (fallback₁ fallback₂ : α) (run₁ run₂ : β → α)
    (h₀ : fallback₁ = fallback₂) (h₁ : ∀ value, run₁ value = run₂ value) (decoded : Option β) :
    resolve fallback₁ run₁ decoded = resolve fallback₂ run₂ decoded := by
  cases decoded with
  | none => exact h₀
  | some value => exact h₁ value

theorem resolve_property {α β : Type*} (property : α → Prop)
    (fallback : α) (run : β → α) (decoded : Option β)
    (h₀ : property fallback) (h₁ : ∀ value, property (run value)) :
    property (resolve fallback run decoded) := by
  cases decoded with
  | none => exact h₀
  | some value => exact h₁ value

theorem resolve_relation {α β γ : Type*} (relation : α → γ → Prop)
    (fallback₁ : α) (fallback₂ : γ) (run₁ : β → α) (run₂ : β → γ) (decoded : Option β)
    (h₀ : relation fallback₁ fallback₂) (h₁ : ∀ value, relation (run₁ value) (run₂ value)) :
    relation (resolve fallback₁ run₁ decoded) (resolve fallback₂ run₂ decoded) := by
  cases decoded with
  | none => exact h₀
  | some value => exact h₁ value

theorem decoded_event_le {β : Type*} [Fintype β]
    (decoded : PMF (Option β)) (target : PMF β)
    (hmass : ∀ value, decoded (some value) ≤ target value) (event : β → Prop) :
    decoded.toOuterMeasure {value | supported event value} ≤
      target.toOuterMeasure {value | event value} := by
  classical
  let selected : Set (Option β) := {value | supported event value}
  change decoded.toOuterMeasure selected ≤ _
  rw [PMF.toOuterMeasure_apply_fintype, Fintype.sum_option, PMF.toOuterMeasure_apply_fintype]
  have hnone : (none : Option β) ∉ selected := by
    change ¬ False
    exact not_false
  rw [Set.indicator_of_notMem hnone, zero_add]
  apply Finset.sum_le_sum
  intro value _
  by_cases h : event value
  · have hsome : some value ∈ selected := by change event value; exact h
    rw [Set.indicator_of_mem hsome, Set.indicator_of_mem h]
    exact hmass value
  · have hsome : some value ∉ selected := by change ¬ event value; exact h
    rw [Set.indicator_of_notMem hsome, Set.indicator_of_notMem h]

/-- A symbolic transfer theorem. Keeping the probability masses as parameters
also prevents proof elaboration from enumerating a concrete machine-word space. -/
theorem transfer_supported {α β : Type*} [Fintype β]
    (source : PMF α) (decoded : PMF (Option β)) (target : PMF β)
    (decode : α → Option β) (hlaw : source.map decode = decoded)
    (hmass : ∀ value, decoded (some value) ≤ target value) (event : β → Prop) :
    source.toOuterMeasure {value | supported event (decode value)} ≤
      target.toOuterMeasure {value | event value} := by
  classical
  let selected : Set (Option β) := {value | supported event value}
  have hdom : decoded.toOuterMeasure selected ≤ target.toOuterMeasure {value | event value} := by
    exact decoded_event_le decoded target hmass event
  have hset : {value | supported event (decode value)} = decode ⁻¹' selected := rfl
  have hstart := congrArg (fun s : Set α => source.toOuterMeasure s) hset
  have hpre := PMF.toOuterMeasure_map_apply decode source selected
  have hdecoded := congrArg (fun mass : PMF (Option β) => mass.toOuterMeasure selected) hlaw
  exact hstart.le.trans (hpre.symm.le.trans (hdecoded.le.trans hdom))

/-- The largest prime below `2^32`. Its primality is checked from a Lucas
certificate, rather than a native primality test or an assumed field law. -/
def prime : Nat := 4294967291

theorem prime_isPrime : Nat.Prime prime := by
  change Nat.Prime 4294967291
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 5, 19, 22605091] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 23, 181] }])

instance : Fact prime.Prime := ⟨prime_isPrime⟩

def digitSize : Nat := 4294967296

theorem prime_le_digitSize : prime ≤ digitSize := by norm_num [prime, digitSize]

theorem word_size : UInt64.size = digitSize * digitSize := by rfl

/-- Split a square-sized finite range into two digits through an equivalence. -/
def splitDigits {α : Type*} {size : Nat} (width : Nat) (h : size = width * width)
    (word : α ≃ Fin size) : α ≃ (Fin width × Fin width) :=
  word.trans ((finCongr h).trans finProdFinEquiv.symm)

/-- Compose the digit equivalence through a symbolic radix. This keeps the
independent kernel from unfolding division of a variable by a large literal
while checking the equivalence's type. Native evaluation is unchanged. -/
def digitsEquiv : UInt64 ≃ (Fin digitSize × Fin digitSize) :=
  splitDigits digitSize word_size ((SplitMix.outputEquiv 0).trans SplitMix.finEquiv)

def embed (pair : Fin prime × Fin prime) : Fin digitSize × Fin digitSize :=
  (Fin.castLE prime_le_digitSize pair.1, Fin.castLE prime_le_digitSize pair.2)

/-- Decode at a symbolic bound. Separating this function from the concrete
word equivalence avoids reducing an unknown word modulo a large literal while
the independent kernel checks dependent range proofs. -/
def decodeDigits {width : Nat} (bound : Nat) (digits : Fin width × Fin width) :
    Option (Fin bound × Fin bound) :=
  if h : digits.1.val < bound ∧ digits.2.val < bound then
    some (⟨digits.1.val, h.1⟩, ⟨digits.2.val, h.2⟩)
  else none

theorem decodeDigits_some_iff {width bound : Nat} (hle : bound ≤ width)
    (digits : Fin width × Fin width) (pair : Fin bound × Fin bound) :
    decodeDigits bound digits = some pair ↔
      digits = (Fin.castLE hle pair.1, Fin.castLE hle pair.2) := by
  unfold decodeDigits
  split
  · rename_i h
    constructor
    · intro he
      have hp := Option.some.inj he
      apply Prod.ext <;> apply Fin.ext
      · exact congrArg (fun x : Fin bound × Fin bound => x.1.val) hp
      · exact congrArg (fun x : Fin bound × Fin bound => x.2.val) hp
    · intro he
      subst digits
      simp only [Fin.val_castLE] at h ⊢
  · rename_i h
    constructor
    · intro he
      contradiction
    · intro he
      subst digits
      exact (h ⟨pair.1.isLt, pair.2.isLt⟩).elim

theorem decodeDigits_none {width : Nat} (bound : Nat) (digits : Fin width × Fin width)
    (h : ¬ (digits.1.val < bound ∧ digits.2.val < bound)) : decodeDigits bound digits = none := by
  unfold decodeDigits
  split
  · rename_i hpos
    exact (h hpos).elim
  · rfl

/-- Extraction consumes exactly one mixed word. An unsupported digit yields
`none`; the estimator uses the exact data mean for this case, without retries. -/
def extract (seed : UInt64) : Option (Fin prime × Fin prime) :=
  decodeDigits prime (digitsEquiv seed)

theorem extract_some_iff (seed : UInt64) (pair : Fin prime × Fin prime) :
    extract seed = some pair ↔ seed = digitsEquiv.symm (embed pair) := by
  have hd := decodeDigits_some_iff prime_le_digitSize (digitsEquiv seed) pair
  constructor
  · intro he
    have h : digitsEquiv seed = embed pair := hd.mp he
    exact (digitsEquiv.symm_apply_apply seed).symm.trans (congrArg digitsEquiv.symm h)
  · intro he
    apply hd.mpr
    exact (congrArg digitsEquiv he).trans (digitsEquiv.apply_symm_apply (embed pair))

def extractedProgram : Program (Option (Fin prime × Fin prime)) :=
  SplitMix.seedProgram.map extract

theorem extracted_law : extractedProgram.law = SplitMix.seedProgram.law.map extract :=
  Program.law_map SplitMix.seedProgram extract

/-- Every supported pair has exactly one 64-bit preimage. Its mass is
`2^-64`, without conditioning on successful extraction. -/
theorem extracted_mass (pair : Fin prime × Fin prime) :
    extractedProgram.law (some pair) = (UInt64.size : ENNReal)⁻¹ := by
  classical
  simp only [extractedProgram, Program.law_map, PMF.map_apply,
    eq_comm (a := some pair), extract_some_iff, tsum_ite_eq, SplitMix.seed_mass]

theorem extracted_mass_le (pair : Fin prime × Fin prime) :
    extractedProgram.law (some pair) ≤ (PairwiseGenerator.seedProgram (p := prime)).law pair := by
  rw [extracted_mass, PairwiseGenerator.seed_mass, ← ENNReal.mul_inv (by simp) (by simp)]
  apply ENNReal.inv_le_inv.mpr
  rw [← Nat.cast_mul, word_size]
  exact_mod_cast Nat.mul_self_le_mul_self prime_le_digitSize

/-- Supported events are dominated by the uniform two-digit prime-field law.
This is a subprobability comparison, so no failure event is omitted or silently
renormalized. -/
theorem supported_event_le (event : Fin prime × Fin prime → Prop) :
    extractedProgram.law.toOuterMeasure {value | supported event value} ≤
      (PairwiseGenerator.seedProgram (p := prime)).law.toOuterMeasure {pair | event pair} := by
  exact decoded_event_le extractedProgram.law (PairwiseGenerator.seedProgram (p := prime)).law
    extracted_mass_le event

end Stochastic.Seed64
