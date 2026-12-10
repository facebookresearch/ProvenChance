-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Verification.Syntax

@[expose] public section

namespace Stochastic.Verification

/-- A hash-consed expression node. Hashes select a bucket; structural equality
of the whole node determines identity. Child indices are never hash digests. -/
inductive Node where
  | bvar (index : Nat)
  | sort (level : Universe)
  | const (name : Lean.Name) (levels : List Universe)
  | app (fn arg : Nat)
  | lam (type body : Nat)
  | forallE (type body : Nat)
  | letE (type value body : Nat)
  | nat (value : Nat)
  | string (value : String)
  | proj (name : Lean.Name) (index body : Nat)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, Repr

namespace Node

def children : Node → List Nat
  | .app a b | .lam a b | .forallE a b => [a,b]
  | .letE a b c => [a,b,c]
  | .proj _ _ b => [b]
  | _ => []

def evaluate (resolve : Nat → Option Term) : Node → Option Term
  | .bvar i => some (.bvar i)
  | .sort u => some (.sort u)
  | .const n us => some (.const n us)
  | .app f a => .app <$> resolve f <*> resolve a
  | .lam t b => .lam <$> resolve t <*> resolve b
  | .forallE t b => .forallE <$> resolve t <*> resolve b
  | .letE t v b => .letE <$> resolve t <*> resolve v <*> resolve b
  | .nat n => some (.nat n)
  | .string s => some (.string s)
  | .proj n i b => .proj n i <$> resolve b

def encode : Node → Wire
  | .bvar i => .node 0 [.nat i]
  | .sort u => .node 1 [u.encode]
  | .const n us => .node 2 [.name n, .node 0 (us.map Universe.encode)]
  | .app f a => .node 3 [.nat f, .nat a]
  | .lam t b => .node 4 [.nat t, .nat b]
  | .forallE t b => .node 5 [.nat t, .nat b]
  | .letE t v b => .node 6 [.nat t, .nat v, .nat b]
  | .nat n => .node 7 [.nat n]
  | .string s => .node 8 [.string s]
  | .proj n i b => .node 9 [.name n, .nat i, .nat b]

def decode : Wire → Option Node
  | .node 0 [.nat i] => some (.bvar i)
  | .node 1 [u] => .sort <$> Universe.decode u
  | .node 2 [.name n, .node 0 us] => .const n <$> us.mapM Universe.decode
  | .node 3 [.nat f,.nat a] => some (.app f a)
  | .node 4 [.nat t,.nat b] => some (.lam t b)
  | .node 5 [.nat t,.nat b] => some (.forallE t b)
  | .node 6 [.nat t,.nat v,.nat b] => some (.letE t v b)
  | .node 7 [.nat n] => some (.nat n)
  | .node 8 [.string s] => some (.string s)
  | .node 9 [.name n,.nat i,.nat b] => some (.proj n i b)
  | _ => none

@[simp] theorem decode_encode (node : Node) : decode node.encode = some node := by
  cases node <;> simp [encode, decode, -List.mapM_map]

theorem evaluate_some (resolve : Nat → Option Term) (node : Node)
    (h : ∀ child ∈ node.children, ∃ term, resolve child = some term) :
    ∃ term, node.evaluate resolve = some term := by
  cases node with
  | bvar i => exact ⟨_, rfl⟩
  | sort u => exact ⟨_, rfl⟩
  | const name levels => exact ⟨_, rfl⟩
  | nat n => exact ⟨_, rfl⟩
  | string s => exact ⟨_, rfl⟩
  | app f a =>
    obtain ⟨tf, hf⟩ := h f (by simp [children])
    obtain ⟨ta, ha⟩ := h a (by simp [children])
    exact ⟨.app tf ta, by simp only [evaluate, hf, ha]; rfl⟩
  | lam t b =>
    obtain ⟨tt, ht⟩ := h t (by simp [children])
    obtain ⟨tb, hb⟩ := h b (by simp [children])
    exact ⟨.lam tt tb, by simp only [evaluate, ht, hb]; rfl⟩
  | forallE t b =>
    obtain ⟨tt, ht⟩ := h t (by simp [children])
    obtain ⟨tb, hb⟩ := h b (by simp [children])
    exact ⟨.forallE tt tb, by simp only [evaluate, ht, hb]; rfl⟩
  | letE t v b =>
    obtain ⟨tt, ht⟩ := h t (by simp [children])
    obtain ⟨tv, hv⟩ := h v (by simp [children])
    obtain ⟨tb, hb⟩ := h b (by simp [children])
    exact ⟨.letE tt tv tb, by simp only [evaluate, ht, hv, hb]; rfl⟩
  | proj name index b =>
    obtain ⟨tb, hb⟩ := h b (by simp [children])
    exact ⟨.proj name index tb, by simp [evaluate, hb]⟩

end Node

def Topological (nodes : Array Node) : Prop :=
  ∀ index : Fin nodes.size, ∀ child ∈ nodes[index.val].children, child < index.val

def checkGraph (nodes : Array Node) : Bool :=
  (List.finRange nodes.size).all (fun index =>
    nodes[index.val].children.all (fun child => decide (child < index.val)))

theorem checkGraph_sound {nodes : Array Node} (h : checkGraph nodes = true) : Topological nodes := by
  have hs : ∀ index : Fin nodes.size, True → ∀ child ∈ nodes[index.val].children, child < index.val := by
    simpa only [checkGraph, List.all_eq_true, List.mem_finRange, decide_eq_true_eq] using h
  exact fun index child hc => hs index True.intro child hc

def decodeGraph (nodes : Array Node) : Nat → Nat → Option Term
  | 0, _ => none
  | fuel+1, index => nodes[index]?.bind (Node.evaluate (decodeGraph nodes fuel))

/-- A checked topological graph decodes every in-range root to a genuine
logical term. Equality of roots cannot succeed merely because both decoders
returned `none`. A fuel budget equal to graph size is always sufficient. -/
theorem decodeGraph_some (nodes : Array Node) (htop : Topological nodes)
    (fuel index : Nat) (hi : index < nodes.size) (hf : index < fuel) :
    ∃ term, decodeGraph nodes fuel index = some term := by
  induction fuel generalizing index with
  | zero => omega
  | succ fuel ih =>
    have hc : ∀ child ∈ nodes[index].children, ∃ term, decodeGraph nodes fuel child = some term := by
      intro child hchild
      have hl := htop ⟨index, hi⟩ child hchild
      change child < index at hl
      exact ih child (by omega) (by omega)
    obtain ⟨term, ht⟩ := Node.evaluate_some (decodeGraph nodes fuel) nodes[index] hc
    exact ⟨term, by simp only [decodeGraph, Array.getElem?_eq_getElem hi, Option.bind_some]; exact ht⟩

theorem same_root_same_term (nodes : Array Node) (fuel : Nat) {source exported : Nat}
    (h : source = exported) : decodeGraph nodes fuel source = decodeGraph nodes fuel exported := by
  rw [h]

inductive Field where
  | nat (tag value : Nat)
  | bool (tag : Nat) (value : Bool)
  | names (tag : Nat) (values : List Lean.Name)
  | text (tag : Nat) (value : String)
  | rule (ctor : Lean.Name) (fields rhs : Nat)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

structure Row where
  name : Lean.Name
  levels : List Lean.Name
  kind : Nat
  type : Nat
  value : Option Nat
  fields : List Field
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def checkRow (source exported : Row) : Bool := decide (source = exported)

theorem checkRow_sound {source exported : Row} (h : checkRow source exported = true) :
    source = exported := of_decide_eq_true h

/-- Successful row comparison identifies the full statement and optional
proof/definition body, in addition to every checked declaration field. -/
theorem checkRow_statement (nodes : Array Node) (fuel : Nat) {source exported : Row}
    (h : checkRow source exported = true) :
    decodeGraph nodes fuel source.type = decodeGraph nodes fuel exported.type ∧
    source.value.map (decodeGraph nodes fuel) = exported.value.map (decodeGraph nodes fuel) := by
  rw [checkRow_sound h]
  exact ⟨rfl, rfl⟩

theorem checkRow_decoded (nodes : Array Node) (htop : Topological nodes)
    {source exported : Row} (h : checkRow source exported = true) (hi : source.type < nodes.size) :
    ∃ term, decodeGraph nodes nodes.size source.type = some term ∧
      decodeGraph nodes nodes.size exported.type = some term := by
  obtain ⟨term, ht⟩ := decodeGraph_some nodes htop nodes.size source.type hi hi
  refine ⟨term, ht, ?_⟩
  rw [← checkRow_sound h]
  exact ht

end Stochastic.Verification
