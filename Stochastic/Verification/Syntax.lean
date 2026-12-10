-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Lean.Expr
public import Mathlib.Data.List.Monad

@[expose] public section

namespace Stochastic.Verification

/-- Structural data for a logical export. Names keep their actual components,
including numeric components and escaped identifiers. -/
inductive Wire where
  | nat (value : Nat)
  | string (value : String)
  | name (value : Lean.Name)
  | node (tag : Nat) (children : List Wire)
  deriving Repr

inductive Universe where
  | zero
  | succ (value : Universe)
  | max (left right : Universe)
  | imax (left right : Universe)
  | param (name : Lean.Name)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, Repr

namespace Universe

def toLean : Universe → Lean.Level
  | .zero => .zero
  | .succ l => .succ l.toLean
  | .max a b => .max a.toLean b.toLean
  | .imax a b => .imax a.toLean b.toLean
  | .param n => .param n

def ofLean : Lean.Level → Option Universe
  | .zero => some .zero
  | .succ l => .succ <$> ofLean l
  | .max a b => .max <$> ofLean a <*> ofLean b
  | .imax a b => .imax <$> ofLean a <*> ofLean b
  | .param n => some (.param n)
  | .mvar _ => none

@[simp] theorem ofLean_toLean (u : Universe) : ofLean u.toLean = some u := by
  induction u <;> simp_all [toLean, ofLean] <;> rfl

@[simp] theorem ofLean_list (us : List Universe) :
    (us.map toLean).mapM ofLean = some us := by
  induction us <;> simp_all

def encode : Universe → Wire
  | .zero => .node 0 []
  | .succ l => .node 1 [l.encode]
  | .max a b => .node 2 [a.encode, b.encode]
  | .imax a b => .node 3 [a.encode, b.encode]
  | .param n => .node 4 [.name n]

def decode : Wire → Option Universe
  | .node 0 [] => some .zero
  | .node 1 [l] => .succ <$> decode l
  | .node 2 [a,b] => .max <$> decode a <*> decode b
  | .node 3 [a,b] => .imax <$> decode a <*> decode b
  | .node 4 [.name n] => some (.param n)
  | _ => none

@[simp] theorem decode_encode (u : Universe) : decode u.encode = some u := by
  induction u <;> simp_all [encode, decode] <;> rfl

@[simp] theorem decode_list (us : List Universe) :
    (us.map encode).mapM decode = some us := by
  induction us <;> simp_all

end Universe

/-- The kernel-facing expression syntax. Binder display names, binder
annotations, metadata and the let non-dependency hint are erased; free variables
and metavariables are rejected. Those annotations do not enter kernel typing. -/
inductive Term where
  | bvar (index : Nat)
  | sort (level : Universe)
  | const (name : Lean.Name) (levels : List Universe)
  | app (fn arg : Term)
  | lam (type body : Term)
  | forallE (type body : Term)
  | letE (type value body : Term)
  | nat (value : Nat)
  | string (value : String)
  | proj (name : Lean.Name) (index : Nat) (body : Term)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

namespace Term

def toLean : Term → Lean.Expr
  | .bvar i => .bvar i
  | .sort u => .sort u.toLean
  | .const n us => .const n (us.map Universe.toLean)
  | .app f a => .app f.toLean a.toLean
  | .lam t b => .lam .anonymous t.toLean b.toLean .default
  | .forallE t b => .forallE .anonymous t.toLean b.toLean .default
  | .letE t v b => .letE .anonymous t.toLean v.toLean b.toLean false
  | .nat n => .lit (.natVal n)
  | .string s => .lit (.strVal s)
  | .proj n i b => .proj n i b.toLean

def ofLean : Lean.Expr → Option Term
  | .bvar i => some (.bvar i)
  | .sort u => .sort <$> Universe.ofLean u
  | .const n us => .const n <$> us.mapM Universe.ofLean
  | .app f a => .app <$> ofLean f <*> ofLean a
  | .lam _ t b _ => .lam <$> ofLean t <*> ofLean b
  | .forallE _ t b _ => .forallE <$> ofLean t <*> ofLean b
  | .letE _ t v b _ => .letE <$> ofLean t <*> ofLean v <*> ofLean b
  | .lit (.natVal n) => some (.nat n)
  | .lit (.strVal s) => some (.string s)
  | .proj n i b => .proj n i <$> ofLean b
  | .mdata _ b => ofLean b
  | .fvar _ | .mvar _ => none

@[simp] theorem ofLean_toLean (t : Term) : ofLean t.toLean = some t := by
  induction t <;> simp_all [toLean, ofLean, -List.mapM_map] <;> rfl

def encode : Term → Wire
  | .bvar i => .node 0 [.nat i]
  | .sort u => .node 1 [u.encode]
  | .const n us => .node 2 [.name n, .node 0 (us.map Universe.encode)]
  | .app f a => .node 3 [f.encode, a.encode]
  | .lam t b => .node 4 [t.encode, b.encode]
  | .forallE t b => .node 5 [t.encode, b.encode]
  | .letE t v b => .node 6 [t.encode, v.encode, b.encode]
  | .nat n => .node 7 [.nat n]
  | .string s => .node 8 [.string s]
  | .proj n i b => .node 9 [.name n, .nat i, b.encode]

def decode : Wire → Option Term
  | .node 0 [.nat i] => some (.bvar i)
  | .node 1 [u] => .sort <$> Universe.decode u
  | .node 2 [.name n, .node 0 us] => .const n <$> us.mapM Universe.decode
  | .node 3 [f,a] => .app <$> decode f <*> decode a
  | .node 4 [t,b] => .lam <$> decode t <*> decode b
  | .node 5 [t,b] => .forallE <$> decode t <*> decode b
  | .node 6 [t,v,b] => .letE <$> decode t <*> decode v <*> decode b
  | .node 7 [.nat n] => some (.nat n)
  | .node 8 [.string s] => some (.string s)
  | .node 9 [.name n, .nat i, b] => .proj n i <$> decode b
  | _ => none

@[simp] theorem decode_encode (t : Term) : decode t.encode = some t := by
  induction t <;> simp_all [encode, decode, -List.mapM_map] <;> rfl

theorem encoded_injective : Function.Injective encode := by
  intro a b h
  have hd := congrArg decode h
  simpa only [decode_encode, Option.some.injEq] using hd

/-- A successful comparison identifies the statement and proof syntax; a
certificate for a different statement cannot pass this checker. -/
def compare (source exported : Term) : Bool := decide (source = exported)

theorem compare_sound {source exported : Term} (h : compare source exported = true) :
    source = exported := of_decide_eq_true h

theorem compare_complete (source : Term) : compare source source = true := by
  exact decide_eq_true rfl

end Term
end Stochastic.Verification
