/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.RepairAlgebra
import MMN.TutteMatrix

/-!
# Null vectors of skew-symmetric matrices

For a skew-symmetric matrix A, every null vector x is orthogonal to the image
of A: xᵀAy = 0 for every y. This identity and singularity of odd-order
principal submatrices yield two independent null vectors of a singular even-order matrix.
-/

namespace MMN
open Matrix
open scoped BigOperators Matrix

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]

/-- Linear functional associated with a column. -/
noncomputable def dotLinear (a : I → F) : (I → F) →ₗ[F] F where
  toFun x := x ⬝ᵥ a
  map_add' x y := add_dotProduct x y a
  map_smul' c x := by simp [smul_dotProduct, smul_eq_mul]

/-- A null vector of a skew-symmetric matrix is orthogonal to its image. -/
theorem skew_kernel_dot (A : Matrix I I F) (hA : A.transpose = -A)
    (x y : I → F) (hx : A *ᵥ x = 0) : x ⬝ᵥ (A *ᵥ y) = 0 := by
  have h := Matrix.dotProduct_transpose_mulVec A y x
  rw [hA, Matrix.neg_mulVec, dotProduct_neg, hx, dotProduct_zero, neg_zero] at h
  exact h.symm

/-- Skew symmetry gives the orthogonality condition in `border_free_iff`:
    multiply the bordered system by a null vector on the left. -/
theorem skew_border_orth (A : Matrix I I F) (hA : A.transpose = -A)
    (a b z v : I → F) (s t : F) (hz : A *ᵥ z = 0)
    (hv : A *ᵥ v + s • a + t • b = 0) :
    dotLinear a z*s + dotLinear b z*t = 0 := by
  have h := congrArg (fun w => z ⬝ᵥ w) hv
  rw [dotProduct_add, dotProduct_add, skew_kernel_dot A hA z v hz,
    zero_add, dotProduct_smul, dotProduct_smul, dotProduct_zero] at h
  simpa [dotLinear, smul_eq_mul, mul_comm] using h

/-- A singular skew-symmetric matrix over a field of characteristic different
    from two has two independent null vectors when each one-index deletion has
    odd order. Choose a null vector `x` with `x i ≠ 0`, then extend a nonzero
    null vector of the principal submatrix omitting `i` by zero at `i`.
    Skew symmetry forces the remaining coordinate of `A *ᵥ y` to vanish;
    the values at `i` show that the two null vectors are independent. -/
theorem skew_kernel_pair_of_odd_delete (A : Matrix I I F)
    (hA : A.transpose = -A) (h2 : (2 : F) ≠ 0) (hdet : A.det = 0)
    (hodd : ∀ i : I, Odd (Fintype.card {j : I // j ≠ i})) :
    ∃ x y : I → F, A *ᵥ x = 0 ∧ A *ᵥ y = 0 ∧
      ∀ s t : F, s • x + t • y = 0 → s = 0 ∧ t = 0 := by
  classical
  obtain ⟨x, hxne, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hcoord : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hxne (funext h)
  obtain ⟨i,hi⟩ := hcoord
  let e : {j : I // j ≠ i} ↪ I := Function.Embedding.subtype (· ≠ i)
  let B := A.submatrix e e
  have hB : B.transpose = -B := by
    change (A.submatrix e e).transpose = -A.submatrix e e
    rw [Matrix.transpose_submatrix, hA] <;> rfl
  have hBd : B.det = 0 := det_eq_zero_of_odd_skew B h2 (hodd i) hB
  obtain ⟨z,hzne,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hBd
  let y : I → F := Function.extend e z 0
  have hyi : y i = 0 := by
    apply Function.extend_apply'
    rintro ⟨j,hj⟩
    exact j.prop hj
  have hyne : y ≠ 0 := by
    intro h
    apply hzne
    funext j
    have hh := congrFun h (e j)
    change Function.extend e z 0 (e j) = 0 at hh
    simpa only [e.injective.extend_apply, Pi.zero_apply] using hh
  have hother (j : I) (hj : j ≠ i) : (A *ᵥ y) j = 0 := by
    change (A *ᵥ Function.extend e z 0) j = 0
    rw [mulVec_extend]
    exact congrFun hz ⟨j,hj⟩
  -- All other coordinates of A y vanish, so orthogonality determines the last one.
  have hprod : x i * (A *ᵥ y) i = 0 := by
    have hh := skew_kernel_dot A hA x y hx
    unfold dotProduct at hh
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hother j hj, mul_zero])
      (fun h => (h (Finset.mem_univ i)).elim)] at hh
    exact hh
  have hy : A *ᵥ y = 0 := by
    funext j
    by_cases hj : j = i
    · subst j
      exact (mul_eq_zero.mp hprod).resolve_left hi
    · exact hother j hj
  refine ⟨x,y,hx,hy,fun s t h => ?_⟩
  have hs : s = 0 := by
    have hh := congrFun h i
    change s*x i + t*y i = 0 at hh
    rw [hyi,mul_zero,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_right hi
  have ht : t = 0 := by
    have hh : t • y = 0 := by simpa [hs] using h
    exact (smul_eq_zero.mp hh).resolve_right hyne
  exact ⟨hs,ht⟩

end MMN
