-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.Monotone
@[expose] public section

namespace Stochastic.CFTP.Monotone

/-- A materialized configuration. Updates retain an array of bits rather than
a function that can repeatedly evaluate the complete update history. -/
structure PackedConfiguration (n : Nat) where
  values : Vector Bool n
deriving DecidableEq

namespace PackedConfiguration

def toConfiguration {n : Nat} (state : PackedConfiguration n) : Configuration n :=
  fun site => state.values[site.val]

instance {n : Nat} : CoeFun (PackedConfiguration n) (fun _ => Configuration n) :=
  ⟨toConfiguration⟩

def ofConfiguration {n : Nat} (state : Configuration n) : PackedConfiguration n :=
  ⟨Vector.ofFn state⟩

@[simp] theorem toConfiguration_ofConfiguration {n : Nat} (state : Configuration n) :
    (ofConfiguration state).toConfiguration = state := by
  funext site
  simp [ofConfiguration, toConfiguration]

theorem toConfiguration_injective {n : Nat} :
    Function.Injective (toConfiguration (n := n)) := by
  intro left right equal
  cases left with
  | mk left =>
    cases right with
    | mk right =>
      congr 1
      apply Vector.ext
      intro i bound
      exact congrFun equal ⟨i, bound⟩

@[simp] theorem ofConfiguration_toConfiguration {n : Nat} (state : PackedConfiguration n) :
    ofConfiguration state.toConfiguration = state :=
  toConfiguration_injective (toConfiguration_ofConfiguration state.toConfiguration)

def equiv (n : Nat) : PackedConfiguration n ≃ Configuration n where
  toFun := toConfiguration
  invFun := ofConfiguration
  left_inv := ofConfiguration_toConfiguration
  right_inv := toConfiguration_ofConfiguration

instance {n : Nat} : PartialOrder (PackedConfiguration n) :=
  PartialOrder.lift toConfiguration toConfiguration_injective

instance {n : Nat} : BoundedOrder (PackedConfiguration n) where
  bot := ofConfiguration ⊥
  top := ofConfiguration ⊤
  bot_le := by
    intro state
    change (ofConfiguration ⊥).toConfiguration ≤ state.toConfiguration
    rw [toConfiguration_ofConfiguration]
    exact bot_le
  le_top := by
    intro state
    change state.toConfiguration ≤ (ofConfiguration ⊤).toConfiguration
    rw [toConfiguration_ofConfiguration]
    exact le_top

@[simp] theorem toConfiguration_bot (n : Nat) :
    (⊥ : PackedConfiguration n).toConfiguration = ⊥ :=
  toConfiguration_ofConfiguration ⊥

@[simp] theorem toConfiguration_top (n : Nat) :
    (⊤ : PackedConfiguration n).toConfiguration = ⊤ :=
  toConfiguration_ofConfiguration ⊤

def set {n : Nat} (state : PackedConfiguration n) (site : Fin n) (value : Bool) :
    PackedConfiguration n :=
  ⟨state.values.set site.val value⟩

/-- Materializing an updated state preserves every coordinate exactly. -/
theorem toConfiguration_set {n : Nat} (state : PackedConfiguration n) (site : Fin n)
    (value : Bool) :
    (state.set site value).toConfiguration = Function.update state.toConfiguration site value := by
  funext target
  by_cases same : target = site
  · subst target
    simp [set, toConfiguration]
  · have different : site.val ≠ target.val := by
      intro equal
      exact same (Fin.ext equal.symm)
    simp [set, toConfiguration, different, Function.update_of_ne same]

end PackedConfiguration
end Stochastic.CFTP.Monotone
