-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.Monotone.Execution
public import Stochastic.MCMC.CFTP.CoalescingWord
public import Stochastic.MCMC.CFTP.Monotone.Packed
@[expose] public section

namespace Stochastic.CFTP.Monotone.CycleHeatBath
open scoped ENNReal BigOperators

/-- Two cyclic neighbours. For n ≥ 3 these are the two distinct neighbours
of the usual cycle graph. -/
def previous {n : Nat} (positive : 0 < n) (site : Fin n) : Fin n :=
  ⟨(site.val + n - 1) % n, Nat.mod_lt _ positive⟩

def next {n : Nat} (positive : 0 < n) (site : Fin n) : Fin n :=
  ⟨(site.val + 1) % n, Nat.mod_lt _ positive⟩

def neighbours {n : Nat} (positive : 0 < n) (state : Configuration n) (site : Fin n) : Nat :=
  (state (previous positive site)).toNat + (state (next positive site)).toNat

theorem neighbours_le_two {n : Nat} (positive : 0 < n)
    (state : Configuration n) (site : Fin n) : neighbours positive state site ≤ 2 := by
  unfold neighbours
  cases state (previous positive site) <;> cases state (next positive site) <;> decide

theorem neighbours_mono {n : Nat} (positive : 0 < n)
    {left right : Configuration n} (order : left ≤ right) (site : Fin n) :
    neighbours positive left site ≤ neighbours positive right site :=
  Nat.add_le_add (Bool.toNat_le_toNat (order _)) (Bool.toNat_le_toNat (order _))

/-- Exact 30-way heat-bath ticket. With k up-neighbours the up probability
is 4^k/(4+4^k): 1/5, 1/2, or 4/5. These are the zero-field ferromagnetic
Ising conditional odds 2^(2k-2), with coupling log(2)/2. -/
def threshold (count : Nat) : Nat := 6 + 9 * count

theorem threshold_probability (count : Nat) (range : count ≤ 2) :
    (threshold count : ℚ) / 30 = (4 : ℚ)^count / (4 + (4 : ℚ)^count) := by
  interval_cases count <;> norm_num [threshold]

def value {n : Nat} (positive : 0 < n) (state : Configuration n)
    (site : Fin n) (ticket : Fin 30) : Bool :=
  decide (ticket.val < threshold (neighbours positive state site))

theorem value_mono {n : Nat} (positive : 0 < n)
    {left right : Configuration n} (order : left ≤ right) (site : Fin n) (ticket : Fin 30) :
    value positive left site ticket ≤ value positive right site ticket := by
  have count := neighbours_mono positive order site
  have monotone : threshold (neighbours positive left site) ≤
      threshold (neighbours positive right site) := by unfold threshold; omega
  unfold value
  by_cases l : ticket.val < threshold (neighbours positive left site)
  · have r := lt_of_lt_of_le l monotone
    simp [l, r]
  · simp [l]

def update {n : Nat} (positive : 0 < n) (site : Fin n) (ticket : Fin 30) :
    Configuration n →o Configuration n where
  toFun state := Function.update state site (value positive state site ticket)
  monotone' := by
    intro left right order target
    by_cases same : target = site
    · subst target
      simpa only [Function.update_self] using value_mono positive order site ticket
    · simpa only [Function.update_of_ne same] using order target

theorem update_at {n : Nat} (positive : 0 < n) (site : Fin n) (ticket : Fin 30)
    (state : Configuration n) : update positive site ticket state site = value positive state site ticket :=
  by simpa only [update, OrderHom.coe_mk] using
    (Function.update_self site (value positive state site ticket) state)

theorem update_other {n : Nat} (positive : 0 < n) (site target : Fin n) (ticket : Fin 30)
    (different : target ≠ site) (state : Configuration n) :
    update positive site ticket state target = state target :=
  by simpa only [update, OrderHom.coe_mk] using
    (Function.update_of_ne different (value positive state site ticket) state)

/-- Every single-site map is nonconstant on a cycle with at least two sites.
Thus the terminating example genuinely lies outside one-step coalescence. -/
theorem update_nonconstant {n : Nat} (size : 1 < n) (positive : 0 < n)
    (site : Fin n) (ticket : Fin 30) :
    ∃ left right : Configuration n, update positive site ticket left ≠ update positive site ticket right := by
  let zero : Fin n := ⟨0, by omega⟩
  let one : Fin n := ⟨1, size⟩
  have another : ∃ target : Fin n, target ≠ site := by
    by_cases isZero : site = zero
    · refine ⟨one, ?_⟩
      intro same
      have different := congrArg Fin.val (same.trans isZero)
      change 1 = 0 at different
      omega
    · exact ⟨zero, Ne.symm isZero⟩
  obtain ⟨target, different⟩ := another
  refine ⟨⊥, ⊤, ?_⟩
  intro equal
  have coordinate := congrArg (fun state : Configuration n => state target) equal
  rw [update_other positive site target ticket different,
    update_other positive site target ticket different] at coordinate
  change false = true at coordinate
  cases coordinate

theorem forced_value {n : Nat} (positive : 0 < n) (site : Fin n) (state : Configuration n) :
    value positive state site ⟨29, by decide⟩ = false := by
  have range := neighbours_le_two positive state site
  simp only [value, threshold]
  exact decide_eq_false (by omega)

def force {n : Nat} (positive : 0 < n) (site : Fin n) : Configuration n →o Configuration n :=
  update positive site ⟨29, by decide⟩

theorem force_apply {n : Nat} (positive : 0 < n) (site target : Fin n) (state : Configuration n) :
    force positive site state target = if target = site then false else state target := by
  by_cases same : target = site
  · subst target
    simp only [force, update_at, forced_value, ite_true]
  · simp only [force, update_other positive site target _ same, ite_eq_right same]

/-- A retained forcing update fixes that site throughout backward composition,
regardless of the starting configuration and of updates at other sites. -/
theorem compose_force_at {n : Nat} (positive : 0 < n) (block : Nat)
    (sites : Fin block → Fin n) (state : Configuration n) (target : Fin n)
    (present : ∃ i, sites i = target) : compose (force positive) block sites state target = false := by
  induction block generalizing state with
  | zero => obtain ⟨i, _⟩ := present; exact Fin.elim0 i
  | succ block ih =>
    change force positive (sites 0) (compose (force positive) block (Fin.tail sites) state) target = false
    rw [force_apply]
    by_cases first : target = sites 0
    · exact ite_eq_left first
    · rw [ite_eq_right first]
      apply ih (Fin.tail sites) state
      obtain ⟨i, occurred⟩ := present
      have nonzero : i.val ≠ 0 := by
        intro zero
        have head : i = 0 := Fin.ext zero
        exact first (head ▸ occurred.symm)
      let j : Fin block := ⟨i.val - 1, by omega⟩
      have shifted : j.succ = i := Fin.ext (by dsimp [j]; omega)
      exact ⟨j, by change sites j.succ = target; rw [shifted]; exact occurred⟩

def choice {n : Nat} (site : Fin n) (ticket : Fin 30) : Fin (n * 30) :=
  finProdFinEquiv (site, ticket)

def updates {n : Nat} (positive : 0 < n) (selected : Fin (n * 30)) :
    Configuration n →o Configuration n :=
  let decoded := (finProdFinEquiv (m := n) (n := 30)).symm selected
  update positive decoded.1 decoded.2

theorem updates_choice {n : Nat} (positive : 0 < n) (site : Fin n) (ticket : Fin 30) :
    updates positive (choice site ticket) = update positive site ticket := by
  simp [updates, choice]

theorem compose_choice_force {n : Nat} (positive : 0 < n) (block : Nat)
    (sites : Fin block → Fin n) :
    compose (updates positive) block (fun i => choice (sites i) ⟨29, by decide⟩) =
      compose (force positive) block sites := by
  induction block with
  | zero => rfl
  | succ block ih =>
    simp only [compose, updates_choice]
    change (force positive (sites 0)).comp
      (compose (updates positive) block (fun i => choice (Fin.tail sites i) ⟨29, by decide⟩)) = _
    rw [ih (Fin.tail sites)]

def forcingWord {n : Nat} : Fin n → Fin (n * 30) := fun site => choice site ⟨29, by decide⟩

theorem forcingWord_coalesces {n : Nat} (positive : 0 < n) (state : Configuration n) :
    compose (updates positive) n forcingWord state = ⊥ := by
  rw [show forcingWord = (fun i : Fin n => choice (id i) ⟨29, by decide⟩) from rfl,
    compose_choice_force]
  funext target
  exact compose_force_at positive n id state target ⟨target, rfl⟩

/-- A uniform finite category mass, prepared once for the exact native DDG
sampler. No exponential state-space enumeration occurs in this constructor. -/
def uniformMass (L : Nat) (positive : 0 < L) : Speculative.Mass L :=
  Speculative.Mass.ofRational {
    values := Vector.replicate L 1
    nonnegative := by intro i; simp
    positive := by simpa using (show (0 : ℚ) < L from Nat.cast_pos.mpr positive)
  }

theorem uniformMass_value (L : Nat) (positive : 0 < L) (i : Fin L) :
    (uniformMass L positive).values[i.val] = (1 : ℚ) / L := by
  simp [uniformMass, Speculative.Mass.ofRational_value]

theorem uniformMass_possible (L : Nat) (positive : 0 < L) (i : Fin L) :
    (uniformMass L positive).pmf i ≠ 0 := by
  rw [Speculative.Mass.pmf_apply, uniformMass_value]
  apply ne_of_gt
  apply ENNReal.ofReal_pos.mpr
  exact_mod_cast (div_pos (by norm_num : (0 : ℚ) < 1) (Nat.cast_pos.mpr positive))

noncomputable def encoding (n : Nat) : Configuration n ≃ Fin (2^n) :=
  (Fintype.equivFin (Configuration n)).trans (finCongr (configuration_card n))

theorem encoded_forcingWord_coalesces {n : Nat} (positive : 0 < n) :
    (composePrefix (fun i => encode (encoding n) (updates positive i)) n forcingWord).collapse
      (Nat.two_pow_pos n) = some (encoding n ⊥) := by
  apply (StateMap.collapse_some _ _ _).mpr
  intro state
  have represented := compose_encode_apply (encoding n) (updates positive) n forcingWord
    ((encoding n).symm state)
  rw [Equiv.apply_symm_apply, forcingWord_coalesces] at represented
  exact represented

/-- A full sweep of the forcing ticket is a positive-probability coalescing
word. Termination is proved even though every single-site update is
nonconstant when the cycle has at least two sites. -/
theorem almostSureCoalescence {n : Nat} (positive : 0 < n) :
    AlmostSureCoalescence (Nat.two_pow_pos n)
      (fun i => encode (encoding n) (updates positive i))
      (uniformMass (n * 30) (Nat.mul_pos positive (by decide))).pmf :=
  almostSureCoalescence_of_word _ _ _ n positive forcingWord _
    (fun i => uniformMass_possible _ _ (forcingWord i)) (encoded_forcingWord_coalesces positive)

def packedUpdate {n : Nat} (positive : 0 < n) (site : Fin n) (ticket : Fin 30) :
    PackedConfiguration n →o PackedConfiguration n where
  toFun state := state.set site (value positive state.toConfiguration site ticket)
  monotone' := by
    intro left right order
    change (left.set site (value positive left.toConfiguration site ticket)).toConfiguration ≤
      (right.set site (value positive right.toConfiguration site ticket)).toConfiguration
    rw [PackedConfiguration.toConfiguration_set, PackedConfiguration.toConfiguration_set]
    exact (update positive site ticket).monotone order

@[simp] theorem toConfiguration_packedUpdate {n : Nat} (positive : 0 < n)
    (site : Fin n) (ticket : Fin 30) (state : PackedConfiguration n) :
    (packedUpdate positive site ticket state).toConfiguration =
      update positive site ticket state.toConfiguration :=
  PackedConfiguration.toConfiguration_set state site _

def packedUpdates {n : Nat} (positive : 0 < n) (selected : Fin (n * 30)) :
    PackedConfiguration n →o PackedConfiguration n :=
  let decoded := (finProdFinEquiv (m := n) (n := 30)).symm selected
  packedUpdate positive decoded.1 decoded.2

@[simp] theorem toConfiguration_packedUpdates {n : Nat} (positive : 0 < n)
    (selected : Fin (n * 30)) (state : PackedConfiguration n) :
    (packedUpdates positive selected state).toConfiguration =
      updates positive selected state.toConfiguration :=
  toConfiguration_packedUpdate positive _ _ state

noncomputable def packedEncoding (n : Nat) : PackedConfiguration n ≃ Fin (2^n) :=
  (PackedConfiguration.equiv n).trans (encoding n)

/-- The native array update and the mathematical function update produce the
identical finite-state map. The exponential encoding occurs only in proofs. -/
@[simp] theorem encode_packedUpdates {n : Nat} (positive : 0 < n)
    (selected : Fin (n * 30)) :
    encode (packedEncoding n) (packedUpdates positive selected) =
      encode (encoding n) (updates positive selected) := by
  apply congrArg StateMap.mk
  apply Vector.ext
  intro i bound
  simp only [Vector.getElem_ofFn]
  change (encoding n)
      ((packedUpdates positive selected
        (PackedConfiguration.ofConfiguration ((encoding n).symm ⟨i, bound⟩))).toConfiguration) = _
  rw [toConfiguration_packedUpdates, PackedConfiguration.toConfiguration_ofConfiguration]

theorem packedAlmostSureCoalescence {n : Nat} (positive : 0 < n) :
    AlmostSureCoalescence (Nat.two_pow_pos n)
      (fun i => encode (packedEncoding n) (packedUpdates positive i))
      (uniformMass (n * 30) (Nat.mul_pos positive (by decide))).pmf := by
  simpa only [encode_packedUpdates] using almostSureCoalescence positive

def fromSourceUnbounded {n : Nat} (positive : 0 < n) (reader : USize → IO ByteArray)
    (buffer : BitProgram.Buffer := {}) : IO (PackedConfiguration n × BitProgram.Buffer) :=
  Monotone.fromSourceUnbounded (uniformMass (n * 30) (Nat.mul_pos positive (by decide)))
    (packedUpdates positive) reader buffer

/-- The interacting n-site cycle is executed without enumerating its 2^n
states. The distribution of that same bit execution is stationary, with
almost-sure termination and without a stationary target supplied to it. -/
theorem stationary_law {n : Nat} (positive : 0 < n) :
    FairBitStream.measure.map (fun bits =>
      (Monotone.unboundedBitOutput (uniformMass (n * 30) (Nat.mul_pos positive (by decide)))
        (packedUpdates positive) bits).map (packedEncoding n)) =
      ((coalescedLaw (Nat.two_pow_pos n)
        (fun i => encode (encoding n) (updates positive i))
        (uniformMass (n * 30) (Nat.mul_pos positive (by decide))).pmf
        (almostSureCoalescence positive)).map some).toMeasure :=
  by simpa only [encode_packedUpdates] using
    (unboundedBitOutput_stationary_law _ _ _ _ (packedAlmostSureCoalescence positive))

end Stochastic.CFTP.Monotone.CycleHeatBath
