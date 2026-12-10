-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.AdaptiveOracle
public import Stochastic.Statistics.FiniteVariation
@[expose] public section

/-! The two-wise binary-field counter has an efficient three-query
predictor. It accepts every key, irrespective of the source law. The ideal
random-function acceptance probability is exactly `2⁻³²`; the Boolean
output laws have total variation distance `1 - 2⁻³²`. This gives a concrete
limit to the adaptive query theorem rather than a cryptographic guarantee.
The word `2#32` encodes the field indeterminate, not the natural number two
cast into a field of characteristic two. -/

namespace Stochastic.OracleBoundary
open BinaryField
open scoped BigOperators
abbrev Q := BinaryGenerator.cardinal

def predict (first second : Fin Q) : Fin Q :=
  ((BitVec.ofFin first) ^^^ multiply (2#32) ((BitVec.ofFin second) ^^^ BitVec.ofFin first)).toFin

theorem encoding_zero : BinaryGenerator.fieldEncoding (⟨0,by decide⟩ : Fin Q)=0 := encode_zero

theorem encoding_one : BinaryGenerator.fieldEncoding (⟨1,by decide⟩ : Fin Q)=1 := by
  change encode (1#32)=1
  rw [encode_sum]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ]
  norm_num [BitVec.getLsbD_ofNat]

theorem affine_encoding (coefficients : Fin 2 → Fin Q) (point : Fin Q) :
    BinaryGenerator.fieldEncoding (BinaryGenerator.index coefficients point)=
      BinaryGenerator.fieldEncoding (coefficients 0)+
        BinaryGenerator.fieldEncoding (coefficients 1)*BinaryGenerator.fieldEncoding point := by
  rw [BinaryGenerator.index_eq]
  simp only [FinitePolynomial.index,Equiv.apply_symm_apply,Fin.sum_univ_two,
    Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one]

theorem predict_word_encoding (first second : Word) :
    encode (first ^^^ multiply (2#32) (second ^^^ first))=
      encode first+encode (2#32)*(encode second+encode first) := by
  rw [encode_xor first (multiply (2#32) (second ^^^ first)),
    encode_multiply (2#32) (second ^^^ first),encode_xor second first]

theorem predict_encoding (first second : Fin Q) :
    BinaryGenerator.fieldEncoding (predict first second)=
      BinaryGenerator.fieldEncoding first+encode (2#32)*
        (BinaryGenerator.fieldEncoding second+BinaryGenerator.fieldEncoding first) := by
  change encode (BitVec.ofFin
    ((BitVec.ofFin first ^^^ multiply (2#32) (BitVec.ofFin second ^^^ BitVec.ofFin first)).toFin))=_
  exact (congrArg encode (BitVec.ofFin_toFin _)).trans
    (predict_word_encoding (BitVec.ofFin first) (BitVec.ofFin second))

open BinaryField

theorem index_zero_encoding (coefficients : Fin 2 → Fin Q) :
    BinaryGenerator.fieldEncoding (BinaryGenerator.index coefficients ⟨0,by decide⟩)=
      BinaryGenerator.fieldEncoding (coefficients 0) := by
  calc
    _ = BinaryGenerator.fieldEncoding (coefficients 0)+
        BinaryGenerator.fieldEncoding (coefficients 1)*BinaryGenerator.fieldEncoding (⟨0,by decide⟩ : Fin Q) :=
      affine_encoding coefficients ⟨0,by decide⟩
    _ = BinaryGenerator.fieldEncoding (coefficients 0)+BinaryGenerator.fieldEncoding (coefficients 1)*0 :=
      congrArg (fun x : Element => BinaryGenerator.fieldEncoding (coefficients 0)+
        BinaryGenerator.fieldEncoding (coefficients 1)*x) encoding_zero
    _ = _ := by simp only [mul_zero,add_zero]

open BinaryField

theorem index_one_encoding (coefficients : Fin 2 → Fin Q) :
    BinaryGenerator.fieldEncoding (BinaryGenerator.index coefficients ⟨1,by decide⟩)=
      BinaryGenerator.fieldEncoding (coefficients 0)+BinaryGenerator.fieldEncoding (coefficients 1) := by
  calc
    _ = BinaryGenerator.fieldEncoding (coefficients 0)+
        BinaryGenerator.fieldEncoding (coefficients 1)*BinaryGenerator.fieldEncoding (⟨1,by decide⟩ : Fin Q) :=
      affine_encoding coefficients ⟨1,by decide⟩
    _ = BinaryGenerator.fieldEncoding (coefficients 0)+BinaryGenerator.fieldEncoding (coefficients 1)*1 :=
      congrArg (fun x : Element => BinaryGenerator.fieldEncoding (coefficients 0)+
        BinaryGenerator.fieldEncoding (coefficients 1)*x) encoding_one
    _ = _ := by simp only [mul_one]

open BinaryField

theorem encoded_prediction (first second third : Fin Q) (a b : Element)
    (h0 : BinaryGenerator.fieldEncoding first=a)
    (h1 : BinaryGenerator.fieldEncoding second=a+b)
    (h2 : BinaryGenerator.fieldEncoding third=a+b*encode (2#32)) :
    predict first second=third := by
  have cancel (x y : Element) : x+y+x=y := by
    rw [add_assoc,add_comm y x,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  exact BinaryGenerator.fieldEncoding.injective (calc
    _ = BinaryGenerator.fieldEncoding first+encode (2#32)*
        (BinaryGenerator.fieldEncoding second+BinaryGenerator.fieldEncoding first) := predict_encoding first second
    _ = a+encode (2#32)*(a+b+a) :=
      congrArg₂ (· + ·) h0 (congrArg (encode (2#32) * ·) (congrArg₂ (· + ·) h1 h0))
    _ = a+encode (2#32)*b := congrArg (fun x => a+encode (2#32)*x) (cancel a b)
    _ = a+b*encode (2#32) := congrArg (a + ·) (mul_comm (encode (2#32)) b)
    _ = _ := h2.symm)

open BinaryField

theorem predict_index (coefficients : Fin 2 → Fin Q) :
    predict (BinaryGenerator.index coefficients ⟨0,by decide⟩)
      (BinaryGenerator.index coefficients ⟨1,by decide⟩)=
        BinaryGenerator.index coefficients ⟨2,by decide⟩ :=
  encoded_prediction (BinaryGenerator.index coefficients ⟨0,by decide⟩)
    (BinaryGenerator.index coefficients ⟨1,by decide⟩)
    (BinaryGenerator.index coefficients ⟨2,by decide⟩)
    (BinaryGenerator.fieldEncoding (coefficients 0)) (BinaryGenerator.fieldEncoding (coefficients 1))
    (index_zero_encoding coefficients) (index_one_encoding coefficients) (affine_encoding coefficients ⟨2,by decide⟩)

theorem prediction_correct (words : EntropyVector.Words 1) :
    predict (BinaryGenerator.seededIndex words ⟨0,by decide⟩)
      (BinaryGenerator.seededIndex words ⟨1,by decide⟩)=
        BinaryGenerator.seededIndex words ⟨2,by decide⟩ :=
  predict_index (BinaryGenerator.wordEquiv 1 words)

def distinguish : OracleProgram (Fin Q) (Fin Q) Bool :=
  .query ⟨0,by decide⟩ fun first => .query ⟨1,by decide⟩ fun second =>
    .query ⟨2,by decide⟩ fun third => .pure (decide (predict first second=third))

theorem distinguish_run (oracle : Fin Q → Fin Q) :
    distinguish.run oracle=decide (predict (oracle ⟨0,by decide⟩) (oracle ⟨1,by decide⟩)=oracle ⟨2,by decide⟩) := rfl

theorem accepts_every_key (words : EntropyVector.Words 1) :
    distinguish.run (BinaryGenerator.seededIndex words)=true :=
  (distinguish_run (BinaryGenerator.seededIndex words)).trans (decide_eq_true (prediction_correct words))

open scoped BigOperators

def guessFiber {q : Nat} (guess : (Fin 2 → Fin q) → Fin q) (observations : Fin 2 → Fin q) :
    Fin 3 → Fin q := Fin.snoc observations (guess observations)

theorem guessFiber_injective {q : Nat} (guess : (Fin 2 → Fin q) → Fin q) :
    Function.Injective (guessFiber guess) := by
  intro left right h
  funext i
  simpa only [guessFiber,Fin.snoc_castSucc] using congrFun h i.castSucc

theorem guess_event {q : Nat} (guess : (Fin 2 → Fin q) → Fin q) :
    Finset.univ.filter (fun values : Fin 3 → Fin q => values (Fin.last 2)=guess (Fin.init values)) =
      Finset.univ.image (guessFiber guess) := by
  classical
  ext values
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · intro h
    refine ⟨Fin.init values,?_⟩
    simpa only [guessFiber,← h] using Fin.snoc_init_self values
  · rintro ⟨observations,rfl⟩
    simp only [guessFiber,Fin.snoc_last,Fin.init_snoc]

theorem uniform_guess_mass {q : Nat} (hq : 0 < q) (guess : (Fin 2 → Fin q) → Fin q) :
    ((FinitePolynomial.seedProgram q hq 3).law.map (fun values =>
      decide (values (Fin.last 2)=guess (Fin.init values)))) true=(q : ENNReal)⁻¹ := by
  classical
  rw [PMF.map_apply,tsum_fintype]
  simp only [FinitePolynomial.seed_mass,true_eq_decide_iff]
  rw [← Finset.sum_filter,guess_event]
  rw [Finset.sum_const,Finset.card_image_of_injective _ (guessFiber_injective guess)]
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  have hn : (q : ENNReal) ≠ 0 := by exact_mod_cast hq.ne'
  have ht : (q : ENNReal) ≠ ⊤ := by simp
  calc
    _ = ((q : ENNReal)*(q : ENNReal)⁻¹)^2*(q : ENNReal)⁻¹ := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hn ht]; simp

def guess (observations : Fin 2 → Fin Q) : Fin Q := predict (observations 0) (observations 1)

def test (values : Fin 3 → Fin Q) : Bool :=
  decide (values (Fin.last 2)=guess (Fin.init values))

def points : Fin 3 ↪ Fin Q := Fin.castLEEmb (by decide)

theorem run_eq_test (oracle : Fin Q → Fin Q) :
    distinguish.run oracle = test (fun i => oracle (points i)) := by
  have h (first second third : Fin Q) :
      decide (predict first second=third)=decide (third=predict first second) := by simp only [eq_comm]
  exact (distinguish_run oracle).trans (h (oracle ⟨0,by decide⟩) (oracle ⟨1,by decide⟩) (oracle ⟨2,by decide⟩))

theorem random_function_definition (q : Nat) (hq : 0 < q) :
    OracleProgram.randomFunctionLaw q hq=(FinitePolynomial.seedProgram q hq q).law := rfl

theorem projected_run_law (law : PMF (Fin Q → Fin Q)) :
    law.map (fun oracle => distinguish.run oracle)=
      (law.map (fun oracle i => oracle (points i))).map test := by
  rw [PMF.map_comp]
  apply congrArg (fun f => law.map f)
  funext oracle
  exact run_eq_test oracle

theorem ideal_acceptance :
    ((OracleProgram.randomFunctionLaw Q BinaryGenerator.cardinal_positive).map
      (fun oracle => distinguish.run oracle)) true=(Q : ENNReal)⁻¹ := by
  calc
    _ = ((FinitePolynomial.seedProgram Q BinaryGenerator.cardinal_positive Q).law.map
        (fun oracle => distinguish.run oracle)) true :=
      congrArg (fun law : PMF (Fin Q → Fin Q) =>
        (law.map (fun oracle => distinguish.run oracle)) true)
        (random_function_definition Q BinaryGenerator.cardinal_positive)
    _ = (((FinitePolynomial.seedProgram Q BinaryGenerator.cardinal_positive Q).law.map
        (fun oracle i => oracle (points i))).map test) true :=
      congrArg (fun law : PMF Bool => law true)
        (projected_run_law (FinitePolynomial.seedProgram Q BinaryGenerator.cardinal_positive Q).law)
    _ = ((FinitePolynomial.seedProgram Q BinaryGenerator.cardinal_positive 3).law.map test) true :=
      congrArg (fun law : PMF (Fin 3 → Fin Q) => (law.map test) true)
        (FinitePolynomial.uniform_projection_law BinaryGenerator.cardinal_positive points)
    _ = _ := uniform_guess_mass BinaryGenerator.cardinal_positive guess

theorem source_acceptance (source : PMF (EntropyVector.Words 1)) :
    (source.map (fun words => distinguish.run (BinaryGenerator.seededIndex words))) true=1 := by
  have h : (fun (words : EntropyVector.Words 1) => distinguish.run (BinaryGenerator.seededIndex words)) =
      (fun (_ : EntropyVector.Words 1) => true) := by
    funext words
    exact accepts_every_key words
  rw [h]
  have hm : source.map (fun (_ : EntropyVector.Words 1) => true)=PMF.pure true := PMF.map_const source true
  exact (congrArg (fun law : PMF Bool => law true) hm).trans (by simp)

theorem distinguishing_advantage (source : PMF (EntropyVector.Words 1)) :
    (source.map (fun words => distinguish.run (BinaryGenerator.seededIndex words))) true-
      ((OracleProgram.randomFunctionLaw Q BinaryGenerator.cardinal_positive).map
        (fun oracle => distinguish.run oracle)) true=1-(Q : ENNReal)⁻¹ := by
  rw [source_acceptance,ideal_acceptance]

noncomputable def sourceLaw (source : PMF (EntropyVector.Words 1)) : PMF Bool :=
  source.map (fun words => distinguish.run (BinaryGenerator.seededIndex words))

noncomputable def idealLaw : PMF Bool :=
  (OracleProgram.randomFunctionLaw Q BinaryGenerator.cardinal_positive).map
    (fun oracle => distinguish.run oracle)

theorem sourceLaw_pure (source : PMF (EntropyVector.Words 1)) : sourceLaw source=PMF.pure true := by
  have h : (fun (words : EntropyVector.Words 1) => distinguish.run (BinaryGenerator.seededIndex words)) =
      (fun (_ : EntropyVector.Words 1) => true) := funext accepts_every_key
  exact (congrArg (fun f => source.map f) h).trans (PMF.map_const source true)

theorem idealLaw_mass : idealLaw true=(Q : ENNReal)⁻¹ := ideal_acceptance

theorem distance_exact (source : PMF (EntropyVector.Words 1)) :
    FiniteVariation.distance (sourceLaw source) idealLaw=1-(Q : ℝ)⁻¹ := by
  rw [sourceLaw_pure]
  have h := FiniteVariation.support_distance (PMF.pure true) idealLaw {true}
    (by
      intro value outside
      simp only [Set.mem_singleton_iff] at outside
      simp [FiniteVariation.atom,PMF.pure_apply,outside])
    (by
      intro value inside
      obtain rfl := Set.mem_singleton_iff.mp inside
      simpa [FiniteVariation.atom] using
        ENNReal.toReal_mono ENNReal.one_ne_top (idealLaw.coe_le_one true))
  simpa [FiniteVariation.event,FiniteVariation.atom,idealLaw_mass] using h

theorem exact_total_variation (source : PMF (EntropyVector.Words 1)) :
    ExactTotalVariation (sourceLaw source) idealLaw (1-(Q : ℝ)⁻¹) := by
  have h := FiniteVariation.exact (sourceLaw source) idealLaw
  rw [distance_exact source] at h
  exact h

/-- This test always visits the same three distinct entries. -/
theorem distinguish_footprint (oracle : Fin Q → Fin Q) :
    OracleProgram.footprint (distinguish.trace oracle)=
      ({⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩} : Finset (Fin Q)) := rfl

theorem distinguish_footprint_card (oracle : Fin Q → Fin Q) :
    (OracleProgram.footprint (distinguish.trace oracle)).card=3 := by
  rw [distinguish_footprint]
  decide

theorem distinguish_within_three : distinguish.Within 3 := by
  intro oracle
  rw [distinguish_footprint_card]

theorem distinguish_not_within_two : ¬ distinguish.Within 2 := by
  intro budget
  have h := budget (fun _ => ⟨0,by decide⟩)
  rw [distinguish_footprint_card] at h
  omega

end Stochastic.OracleBoundary
