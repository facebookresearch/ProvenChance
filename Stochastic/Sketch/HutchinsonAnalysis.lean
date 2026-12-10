-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.HutchinsonMoments
public import Stochastic.Sketch.HutchinsonAlgebra
@[expose] public section
namespace Stochastic.Hutchinson
open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def quadratic {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ) : ℝ :=
  ∑ p : Fin n × Fin n, A p.1 p.2*(X p.1*X p.2)

noncomputable def nativeValue {n : Nat} (hn : n ≤ BinaryGenerator.cardinal)
    (A : Matrix (Fin n) (Fin n) ℝ) (source : EntropyVector.Words 2) : ℝ :=
  quadratic A (fun i => RademacherFamily.signs hn i source)

theorem native_pair_memLp {n : Nat} (hn : n ≤ BinaryGenerator.cardinal) (i j : Fin n) (k : Nat) :
    MemLp (fun source => RademacherFamily.signs hn i source*RademacherFamily.signs hn j source)
      k (EntropyVector.seedProgram 2).law.toMeasure := by
  have hi : Measurable (RademacherFamily.signs hn i) :=
    RademacherFamily.sign_measurable (Fin.castLE hn i)
  have hj : Measurable (RademacherFamily.signs hn j) :=
    RademacherFamily.sign_measurable (Fin.castLE hn j)
  apply MemLp.of_bound (hi.mul hj).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun source => by
    norm_num [Pi.mul_apply,Real.norm_eq_abs,abs_mul,RademacherFamily.signs,RademacherFamily.sign,
      Rademacher.sign_abs])

theorem nativeValue_memLp {n : Nat} (hn : n ≤ BinaryGenerator.cardinal)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Nat) :
    MemLp (nativeValue hn A) k (EntropyVector.seedProgram 2).law.toMeasure := by
  exact memLp_finsetSum _ (fun p _ => (native_pair_memLp hn p.1 p.2 k).const_mul (A p.1 p.2))

theorem unbiased {n : Nat} (hn : n ≤ BinaryGenerator.cardinal)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (∫ source, nativeValue hn A source ∂(EntropyVector.seedProgram 2).law.toMeasure)=Matrix.trace A := by
  unfold nativeValue quadratic
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul,native_pair_integral]
    simp [Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,mul_ite]
  · intro p _
    exact ((native_pair_memLp hn p.1 p.2 1).integrable (by norm_num)).const_mul (A p.1 p.2)

theorem nativeValue_second_moment {n : Nat} (hn : n ≤ BinaryGenerator.cardinal)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (∫ source, (nativeValue hn A source)^2 ∂(EntropyVector.seedProgram 2).law.toMeasure) =
      (Matrix.trace A)^2+(∑ p : Fin n × Fin n, ((A p.1 p.2)^2+A p.1 p.2*A p.2 p.1))-
        2*(∑ i : Fin n, (A i i)^2) := by
  have hexp (source : EntropyVector.Words 2) :
      (nativeValue hn A source)^2 =
        ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, A p.1 p.2*A q.1 q.2*
          ((RademacherFamily.signs hn p.1 source*RademacherFamily.signs hn p.2 source)*
            (RademacherFamily.signs hn q.1 source*RademacherFamily.signs hn q.2 source)) := by
    unfold nativeValue quadratic
    rw [pow_two,Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hint (p q : Fin n × Fin n) :
      Integrable (fun source => A p.1 p.2*A q.1 q.2*
        ((RademacherFamily.signs hn p.1 source*RademacherFamily.signs hn p.2 source)*
          (RademacherFamily.signs hn q.1 source*RademacherFamily.signs hn q.2 source)))
        (EntropyVector.seedProgram 2).law.toMeasure := by
    have hp : MemLp (fun source => RademacherFamily.signs hn p.1 source*
        RademacherFamily.signs hn p.2 source) 2 (EntropyVector.seedProgram 2).law.toMeasure := by
      simpa using native_pair_memLp hn p.1 p.2 2
    have hq : MemLp (fun source => RademacherFamily.signs hn q.1 source*
        RademacherFamily.signs hn q.2 source) 2 (EntropyVector.seedProgram 2).law.toMeasure := by
      simpa using native_pair_memLp hn q.1 q.2 2
    exact (hp.integrable_mul hq).const_mul _
  simp_rw [hexp]
  rw [integral_finsetSum]
  · simp_rw [integral_finsetSum _ (fun q _ => hint _ q),integral_const_mul,native_four_integral]
    exact wick_matrix_sum A
  · intro p _
    exact integrable_finsetSum _ (fun q _ => hint p q)

theorem variance_exact {n : Nat} (hn : n ≤ BinaryGenerator.cardinal)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    variance (nativeValue hn A) (EntropyVector.seedProgram 2).law.toMeasure =
      (∑ p : Fin n × Fin n, ((A p.1 p.2)^2+A p.1 p.2*A p.2 p.1))-
        2*(∑ i : Fin n, (A i i)^2) := by
  rw [variance_eq_sub (nativeValue_memLp hn A 2)]
  simp only [Pi.pow_apply]
  rw [nativeValue_second_moment,unbiased]
  ring

end Stochastic.Hutchinson
