-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountSketchSymbolMoments
@[expose] public section
namespace Stochastic.CountSketch
open scoped BigOperators

def kernel (b : Nat) (x y : Fin BinaryGenerator.cardinal) : ℝ :=
  if bucket b x=bucket b y then signed b x*signed b y else 0

theorem kernel_self (b : Nat) (x : Fin BinaryGenerator.cardinal) : kernel b x x=1 := by
  simp only [kernel,↓reduceIte,← pow_two,signed_sq]

theorem kernel_sq (b : Nat) (x y : Fin BinaryGenerator.cardinal) :
    kernel b x y^2=if bucket b x=bucket b y then 1 else 0 := by
  by_cases h : bucket b x=bucket b y
  · simp only [kernel,h,↓reduceIte,mul_pow,signed_sq,one_mul]
  · simp [kernel,h]

theorem kernel_as_sum (b : Nat) (x y : Fin BinaryGenerator.cardinal) :
    kernel b x y=∑ k : Fin (2^b), cell b k x*cell b k y := by
  have hselected : kernel b x y=cell b (bucket b x) x*cell b (bucket b x) y := by
    by_cases h : bucket b x=bucket b y
    · simp [kernel,cell,h]
    · simp [kernel,cell,h,Ne.symm h]
  rw [hselected]
  symm
  apply Finset.sum_eq_single (bucket b x)
  · intro k _ hk
    simp only [cell,Ne.symm hk,↓reduceIte,zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem kernel_product_as_sum (b : Nat) (x y z : Fin BinaryGenerator.cardinal) :
    kernel b x z*kernel b y z=∑ k : Fin (2^b), (cell b k x*cell b k y)*unit b k z := by
  have hselected : kernel b x z*kernel b y z=
      (cell b (bucket b z) x*cell b (bucket b z) y)*unit b (bucket b z) z := by
    by_cases hx : bucket b x=bucket b z <;> by_cases hy : bucket b y=bucket b z
    · simp only [kernel,cell,unit,hx,hy,↓reduceIte,one_mul,mul_one]
      calc
        _ = (signed b x*signed b y)*(signed b z)^2 := by ring
        _ = _ := by rw [signed_sq,mul_one]
    · simp [kernel,cell,unit,hx,hy]
    · simp [kernel,cell,unit,hx,hy]
    · simp [kernel,cell,unit,hx,hy]
  rw [hselected]
  symm
  apply Finset.sum_eq_single (bucket b z)
  · intro k _ hk
    simp only [unit,Ne.symm hk,↓reduceIte,mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

end Stochastic.CountSketch
