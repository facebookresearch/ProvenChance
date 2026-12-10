-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Verification.Graph
public import Stochastic.Verification.Cache

@[expose] public section

namespace Stochastic.Verification

/-- Witnesses associate every canonical node with an actual imported or parsed
Lean expression. Checking local edges avoids expanding the shared expression
graph into a tree, and makes correctness independent of the interning cache. -/
def childMatches (witnesses : Array Lean.Expr) (expression : Lean.Expr) (index : Nat) : Bool :=
  match witnesses[index]? with
  | none => false
  | some witness => cachedKernelExprEq expression witness

theorem childMatches_sound (witnesses : Array Lean.Expr) (expression : Lean.Expr) (index : Nat)
    (h : childMatches witnesses expression index = true) :
    ∃ witness, witnesses[index]? = some witness ∧ Term.ofLean expression = Term.ofLean witness := by
  cases he : witnesses[index]? with
  | none => simp [childMatches, he] at h
  | some witness => exact ⟨witness, rfl, cachedKernelExprEq_sound _ _ (by simpa [childMatches, he] using h)⟩

theorem childMatches_resolve (witnesses : Array Lean.Expr) (resolve : Nat → Option Term)
    (expression : Lean.Expr) (index : Nat)
    (hr : ∀ witness, witnesses[index]? = some witness → resolve index = Term.ofLean witness)
    (h : childMatches witnesses expression index = true) :
    resolve index = Term.ofLean expression := by
  obtain ⟨witness, hw, he⟩ := childMatches_sound witnesses expression index h
  exact (hr witness hw).trans he.symm

def checkNodeWitness (witnesses : Array Lean.Expr) : Lean.Expr → Node → Bool
  | .mdata _ body, node => checkNodeWitness witnesses body node
  | .bvar i, .bvar j => i == j
  | .sort u, .sort v => Universe.ofLean u == some v
  | .const n us, .const m vs => n == m && us.mapM Universe.ofLean == some vs
  | .app f a, .app i j => childMatches witnesses f i && childMatches witnesses a j
  | .lam _ t b _, .lam i j => childMatches witnesses t i && childMatches witnesses b j
  | .forallE _ t b _, .forallE i j => childMatches witnesses t i && childMatches witnesses b j
  | .letE _ t v b _, .letE i j k =>
      childMatches witnesses t i && childMatches witnesses v j && childMatches witnesses b k
  | .lit (.natVal n), .nat m => n == m
  | .lit (.strVal s), .string t => s == t
  | .proj n i b, .proj m j k => n == m && i == j && childMatches witnesses b k
  | _, _ => false

theorem checkNodeWitness_sound (witnesses : Array Lean.Expr) (expression : Lean.Expr) (node : Node)
    (resolve : Nat → Option Term)
    (hr : ∀ child ∈ node.children, ∀ witness,
      witnesses[child]? = some witness → resolve child = Term.ofLean witness)
    (h : checkNodeWitness witnesses expression node = true) :
    node.evaluate resolve = Term.ofLean expression := by
  induction expression generalizing node with
  | bvar i => cases node <;> simp_all [checkNodeWitness, Node.evaluate, Term.ofLean]
  | sort u => cases node <;> simp_all [checkNodeWitness, Node.evaluate, Term.ofLean]
  | const name levels => cases node <;> simp_all [checkNodeWitness, Node.evaluate, Term.ofLean]
  | fvar id => cases node <;> simp [checkNodeWitness] at h
  | mvar id => cases node <;> simp [checkNodeWitness] at h
  | lit literal => cases literal <;> cases node <;> simp_all [checkNodeWitness, Node.evaluate, Term.ofLean]
  | mdata metadata body ih => exact ih node hr h
  | app f a fIH aIH =>
    cases node <;> simp only [checkNodeWitness, Bool.and_eq_true, Bool.false_eq_true] at h
    case app i j =>
      have hf := childMatches_resolve witnesses resolve f i (hr i (by simp [Node.children])) h.1
      have ha := childMatches_resolve witnesses resolve a j (hr j (by simp [Node.children])) h.2
      simp only [Node.evaluate, Term.ofLean, hf, ha]
  | lam name type body info typeIH bodyIH =>
    cases node <;> simp only [checkNodeWitness, Bool.and_eq_true, Bool.false_eq_true] at h
    case lam i j =>
      have ht := childMatches_resolve witnesses resolve type i (hr i (by simp [Node.children])) h.1
      have hb := childMatches_resolve witnesses resolve body j (hr j (by simp [Node.children])) h.2
      simp only [Node.evaluate, Term.ofLean, ht, hb]
  | forallE name type body info typeIH bodyIH =>
    cases node <;> simp only [checkNodeWitness, Bool.and_eq_true, Bool.false_eq_true] at h
    case forallE i j =>
      have ht := childMatches_resolve witnesses resolve type i (hr i (by simp [Node.children])) h.1
      have hb := childMatches_resolve witnesses resolve body j (hr j (by simp [Node.children])) h.2
      simp only [Node.evaluate, Term.ofLean, ht, hb]
  | letE name type value body nondep typeIH valueIH bodyIH =>
    cases node <;> simp only [checkNodeWitness, Bool.and_eq_true, Bool.false_eq_true] at h
    case letE i j k =>
      have ht := childMatches_resolve witnesses resolve type i (hr i (by simp [Node.children])) h.1.1
      have hv := childMatches_resolve witnesses resolve value j (hr j (by simp [Node.children])) h.1.2
      have hb := childMatches_resolve witnesses resolve body k (hr k (by simp [Node.children])) h.2
      simp only [Node.evaluate, Term.ofLean, ht, hv, hb]
  | proj name index body ih =>
    cases node <;> simp only [checkNodeWitness, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    case proj otherName otherIndex child =>
      rcases h with ⟨⟨rfl, rfl⟩, hc⟩
      have hb := childMatches_resolve witnesses resolve body child (hr child (by simp [Node.children])) hc
      simp only [Node.evaluate, Term.ofLean, hb]

def checkWitnessGraph (nodes : Array Node) (witnesses : Array Lean.Expr) : Bool :=
  decide (nodes.size = witnesses.size) && checkGraph nodes &&
    (List.finRange nodes.size).all (fun index =>
      match witnesses[index.val]? with
      | none => false
      | some expression => checkNodeWitness witnesses expression nodes[index.val])

theorem checkWitnessGraph_topological (nodes : Array Node) (witnesses : Array Lean.Expr)
    (h : checkWitnessGraph nodes witnesses = true) : Topological nodes := by
  simp only [checkWitnessGraph, Bool.and_eq_true] at h
  exact checkGraph_sound h.1.2

theorem checkWitnessGraph_node (nodes : Array Node) (witnesses : Array Lean.Expr)
    (h : checkWitnessGraph nodes witnesses = true) (index : Fin nodes.size)
    (expression : Lean.Expr) (he : witnesses[index.val]? = some expression) :
    checkNodeWitness witnesses expression nodes[index.val] = true := by
  simp only [checkWitnessGraph, Bool.and_eq_true] at h
  have hall := (List.all_eq_true.mp h.2) index (List.mem_finRange _)
  simpa only [he] using hall

/-- Every root decodes to the expression carried by its witness. The proof
uses only the checked local edges and topological order, not hash-consing or
memoization correctness. The statement covers any adequate fuel budget. -/
theorem checkWitnessGraph_sound (nodes : Array Node) (witnesses : Array Lean.Expr)
    (h : checkWitnessGraph nodes witnesses = true) (fuel index : Nat)
    (hi : index < nodes.size) (hf : index < fuel) (expression : Lean.Expr)
    (he : witnesses[index]? = some expression) :
    decodeGraph nodes fuel index = Term.ofLean expression := by
  induction fuel generalizing index expression with
  | zero => omega
  | succ fuel ih =>
    have hr : ∀ child ∈ nodes[index].children, ∀ witness,
        witnesses[child]? = some witness → decodeGraph nodes fuel child = Term.ofLean witness := by
      intro child hc witness hw
      have hl := checkWitnessGraph_topological nodes witnesses h ⟨index, hi⟩ child hc
      change child < index at hl
      exact ih child (by omega) (by omega) witness hw
    simp only [decodeGraph, Array.getElem?_eq_getElem hi, Option.bind_some]
    exact checkNodeWitness_sound witnesses expression nodes[index] (decodeGraph nodes fuel) hr
      (checkWitnessGraph_node nodes witnesses h ⟨index, hi⟩ expression he)

def checkRootWitness (nodes : Array Node) (witnesses : Array Lean.Expr)
    (expression : Lean.Expr) (index : Nat) : Bool :=
  decide (index < nodes.size) && childMatches witnesses expression index

theorem checkRootWitness_sound (nodes : Array Node) (witnesses : Array Lean.Expr)
    (hgraph : checkWitnessGraph nodes witnesses = true) (expression : Lean.Expr) (index : Nat)
    (hroot : checkRootWitness nodes witnesses expression index = true) :
    ∃ term, Term.ofLean expression = some term ∧ decodeGraph nodes nodes.size index = some term := by
  simp only [checkRootWitness, Bool.and_eq_true, decide_eq_true_eq] at hroot
  obtain ⟨witness, hw, he⟩ := childMatches_sound witnesses expression index hroot.2
  obtain ⟨term, ht⟩ := decodeGraph_some nodes
    (checkWitnessGraph_topological nodes witnesses hgraph) nodes.size index hroot.1 hroot.1
  refine ⟨term, ?_, ht⟩
  rw [he, ← checkWitnessGraph_sound nodes witnesses hgraph nodes.size index hroot.1 hroot.1 witness hw]
  exact ht

/-- Exact source/export statement correspondence follows from the independently
checked witness graph and root checks, even if the interning algorithm or its
cache assigned an incorrect index. Both expressions decode to a genuine term. -/
theorem checked_source_export (nodes : Array Node) (witnesses : Array Lean.Expr)
    (hgraph : checkWitnessGraph nodes witnesses = true)
    (source exported : Lean.Expr) (index : Nat)
    (hs : checkRootWitness nodes witnesses source index = true)
    (he : checkRootWitness nodes witnesses exported index = true) :
    ∃ term, Term.ofLean source = some term ∧ Term.ofLean exported = some term := by
  obtain ⟨term, ht, hd⟩ := checkRootWitness_sound nodes witnesses hgraph source index hs
  obtain ⟨other, ho, heq⟩ := checkRootWitness_sound nodes witnesses hgraph exported index he
  have hequal : term = other := Option.some.inj (hd.symm.trans heq)
  exact ⟨term, ht, by rwa [← hequal] at ho⟩

/-- Two independently checked witness arrays for one canonical node graph
certify the same root term. Keeping the imported and parsed arrays separate
preserves expression sharing without weakening the provenance requirement. -/
theorem checked_separate_source_export (nodes : Array Node)
    (sourceWitnesses exportWitnesses : Array Lean.Expr)
    (hsgraph : checkWitnessGraph nodes sourceWitnesses = true)
    (hegraph : checkWitnessGraph nodes exportWitnesses = true)
    (source exported : Lean.Expr) (index : Nat)
    (hs : checkRootWitness nodes sourceWitnesses source index = true)
    (he : checkRootWitness nodes exportWitnesses exported index = true) :
    ∃ term, Term.ofLean source = some term ∧ Term.ofLean exported = some term := by
  obtain ⟨term, ht, hd⟩ := checkRootWitness_sound nodes sourceWitnesses hsgraph source index hs
  obtain ⟨other, ho, heq⟩ := checkRootWitness_sound nodes exportWitnesses hegraph exported index he
  have hequal : term = other := Option.some.inj (hd.symm.trans heq)
  exact ⟨term, ht, by rwa [← hequal] at ho⟩

end Stochastic.Verification
