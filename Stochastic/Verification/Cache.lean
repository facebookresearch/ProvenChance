-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Verification.Syntax

@[expose] public section

namespace Stochastic.Verification

/-- A cache equality with a proved logical meaning. Metadata is erased;
open variables are rejected by the graph interner. Hashes only select buckets and never
establish expression identity; no opaque native expression equality is used. -/
def kernelExprEq : Lean.Expr → Lean.Expr → Bool
  | .mdata _ source, exported => kernelExprEq source exported
  | source, .mdata _ exported => kernelExprEq source exported
  | .bvar i, .bvar j => i == j
  | .sort u, .sort v => Universe.ofLean u == Universe.ofLean v
  | .const n us, .const m vs => n == m && us.mapM Universe.ofLean == vs.mapM Universe.ofLean
  | .app f a, .app g b => kernelExprEq f g && kernelExprEq a b
  | .lam _ t b _, .lam _ s c _ => kernelExprEq t s && kernelExprEq b c
  | .forallE _ t b _, .forallE _ s c _ => kernelExprEq t s && kernelExprEq b c
  | .letE _ t v b _, .letE _ s w c _ => kernelExprEq t s && kernelExprEq v w && kernelExprEq b c
  | .lit (.natVal n), .lit (.natVal m) => n == m
  | .lit (.strVal s), .lit (.strVal t) => s == t
  | .proj n i b, .proj m j c => n == m && i == j && kernelExprEq b c
  | .fvar i, .fvar j => i.name == j.name
  | .mvar i, .mvar j => i.name == j.name
  | _, _ => false
termination_by source exported => sizeOf source + sizeOf exported

theorem kernelExprEq_sound (source exported : Lean.Expr) (h : kernelExprEq source exported = true) :
    Term.ofLean source = Term.ofLean exported := by
  fun_induction kernelExprEq source exported <;> simp_all [Term.ofLean]

theorem kernelExprEq_mdata_right (source exported : Lean.Expr) (data : Lean.MData) :
    kernelExprEq source (.mdata data exported) = kernelExprEq source exported := by
  induction source <;> simp_all [kernelExprEq]

theorem kernelExprEq_refl (expression : Lean.Expr) : kernelExprEq expression expression = true := by
  induction expression <;> (try simp_all [kernelExprEq])
  case lit literal => cases literal <;> simp [kernelExprEq]
  case mdata data body ih => rw [kernelExprEq_mdata_right,ih]

/-- Lean's safe pointer-sharing optimization has exactly the structural
checker as its logical definition. The supplied reflexivity proof permits
the compiler to skip repeated traversal of the same shared expression.
Distinct expressions still require the complete structural comparison. -/
def cachedKernelExprEq (source exported : Lean.Expr) : Bool :=
  withPtrEq source exported (fun _ => kernelExprEq source exported)
    (fun h => by rw [h]; exact kernelExprEq_refl exported)

theorem cachedKernelExprEq_sound (source exported : Lean.Expr)
    (h : cachedKernelExprEq source exported = true) : Term.ofLean source = Term.ofLean exported :=
  kernelExprEq_sound source exported h

/-- Direct logical validation requires a supported source expression.
The raw cache comparator also compares open syntax reflexively; equality of
two failed decodings alone is not a successful logical validation. -/
def supportedKernelExprEq (source exported : Lean.Expr) : Bool :=
  (Term.ofLean source).isSome && cachedKernelExprEq source exported

theorem supportedKernelExprEq_sound (source exported : Lean.Expr)
    (accepted : supportedKernelExprEq source exported=true) :
    ∃ term, Term.ofLean source=some term ∧ Term.ofLean exported=some term := by
  have parts : (Term.ofLean source).isSome=true ∧ cachedKernelExprEq source exported=true := by
    simpa only [supportedKernelExprEq,Bool.and_eq_true] using accepted
  obtain ⟨supported,equal⟩ := parts
  obtain ⟨term,decoded⟩ := Option.isSome_iff_exists.mp supported
  exact ⟨term,decoded,(cachedKernelExprEq_sound source exported equal).symm.trans decoded⟩

theorem supportedKernelExprEq_refl (source : Lean.Expr)
    (supported : (Term.ofLean source).isSome=true) : supportedKernelExprEq source source=true := by
  change ((Term.ofLean source).isSome && kernelExprEq source source)=true
  rw [supported,kernelExprEq_refl]
  rfl

structure ExprKey where
  value : Lean.Expr

instance : BEq ExprKey := ⟨fun a b => cachedKernelExprEq a.value b.value⟩
instance : Hashable ExprKey := ⟨fun key => key.value.hash⟩

theorem ExprKey.cache_hit_sound (source exported : ExprKey) (h : (source == exported) = true) :
    Term.ofLean source.value = Term.ofLean exported.value :=
  cachedKernelExprEq_sound source.value exported.value h

end Stochastic.Verification
