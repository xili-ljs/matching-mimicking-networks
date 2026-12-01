/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.PaddedSelection

/-!
# Two-stage Schur elimination

Eliminate the interior and then the balanced root-partner block; compare nonsingularity
on optional boundary restrictions.
-/

namespace MMN
open Matrix
open scoped BigOperators

variable {F I R W : Type*} [Field F] [Fintype I] [DecidableEq I]
  [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W]

/-- Original (or padded) matrix with interior I, boundary R⊕W, and roots R.
The first copy of R labels the distinct partners of the roots. -/
noncomputable def fullPaddedMatrix (A : Matrix I I F) (B : Matrix I (R ⊕ W) F)
    (D : Matrix I R F) (H : Matrix (R ⊕ W) (R ⊕ W) F)
    (K : Matrix R (R ⊕ W) F) : Matrix (I ⊕ ((R ⊕ W) ⊕ R)) (I ⊕ ((R ⊕ W) ⊕ R)) F :=
  Matrix.fromBlocks A (Matrix.fromCols B D) (-(Matrix.fromCols B D).transpose)
    (Matrix.fromBlocks H (-K.transpose) K 0)

/-- Explicit first elimination. Only its two displayed blocks matter. -/
noncomputable def firstPaddedMatrix (H : Matrix (R ⊕ W) (R ⊕ W) F)
    (K : Matrix R (R ⊕ W) F) : Matrix ((R ⊕ W) ⊕ R) ((R ⊕ W) ⊕ R) F :=
  Matrix.fromBlocks H (-K.transpose) K 0

theorem fullPaddedMatrix_skew (A : Matrix I I F) (B : Matrix I (R ⊕ W) F)
    (D : Matrix I R F) (H : Matrix (R ⊕ W) (R ⊕ W) F) (K : Matrix R (R ⊕ W) F)
    (hA : A.transpose = -A) (hH : H.transpose = -H) :
    (fullPaddedMatrix A B D H K).transpose = -fullPaddedMatrix A B D H K := by
  have ha (i j : I) : A j i = -A i j := congrFun (congrFun hA i) j
  have hh (i j : R ⊕ W) : H j i = -H i j := congrFun (congrFun hH i) j
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · exact ha i j
  · simp [fullPaddedMatrix, Matrix.transpose_apply]
  · simp [fullPaddedMatrix, Matrix.transpose_apply]
  · rcases i with i | i <;> rcases j with j | j
    · exact hh i j
    · simp [fullPaddedMatrix, Matrix.transpose_apply]
    · simp [fullPaddedMatrix, Matrix.transpose_apply]
    · simp [fullPaddedMatrix, Matrix.transpose_apply]

/-- Schur elimination of the mandatory interior, with root-root zero. -/
theorem first_padded_elimination (A : Matrix I I F) (B : Matrix I (R ⊕ W) F)
    (D : Matrix I R F) (H : Matrix (R ⊕ W) (R ⊕ W) F) (K : Matrix R (R ⊕ W) F)
    (hA : A.det ≠ 0) (hsk : A.transpose = -A)
    (hzero : D.transpose * A⁻¹ * D = 0) :
    skewSchur A (Matrix.fromCols B D) (Matrix.fromBlocks H (-K.transpose) K 0) =
      firstPaddedMatrix (H + B.transpose * A⁻¹ * B) (K + D.transpose * A⁻¹ * B) := by
  have hc : (D.transpose * A⁻¹ * B).transpose = -(B.transpose * A⁻¹ * D) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      transpose_inv_of_skew A hA hsk, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  unfold skewSchur firstPaddedMatrix
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
  ext (i | i) (j | j)
  · rfl
  · have h := congrFun (congrFun hc i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    change -K j i + (B.transpose * A⁻¹ * D) i j = -(K + D.transpose * A⁻¹ * B) j i
    rw [Matrix.add_apply, neg_add, h, neg_neg]
  · rfl
  · change (0 : F) + (D.transpose * A⁻¹ * D) i j = 0
    simp [hzero]

/-- Reorder the boundary so that the balanced partner/root block comes first. -/
def rootShuffle (R W : Type*) : ((R ⊕ R) ⊕ W) ≃ ((R ⊕ W) ⊕ R) where
  toFun
    | .inl (.inl r) => .inl (.inl r)
    | .inl (.inr r) => .inr r
    | .inr w => .inl (.inr w)
  invFun
    | .inl (.inl r) => .inl (.inl r)
    | .inl (.inr w) => .inr w
    | .inr r => .inl (.inr r)
  left_inv := by rintro ((r | r) | w) <;> rfl
  right_inv := by rintro ((r | w) | r) <;> rfl

/-- The two fixed root couplings. They are never perturbed by compression. -/
noncomputable def rootL (K : Matrix R (R ⊕ W) F) : Matrix R R F :=
  -(K.submatrix id Sum.inl).transpose

noncomputable def rootU (K : Matrix R (R ⊕ W) F) : Matrix R W F :=
  K.submatrix id Sum.inr

/-- Residual matrix on W after the second elimination. -/
noncomputable def pushedResidual (H : Matrix (R ⊕ W) (R ⊕ W) F)
    (K : Matrix R (R ⊕ W) F) : Matrix W W F :=
  (Matrix.fromRows (((rootL K)⁻¹).transpose * rootU K) (1 : Matrix W W F)).transpose * H *
    Matrix.fromRows (((rootL K)⁻¹).transpose * rootU K) (1 : Matrix W W F)

/-- For every optional restriction, the first-stage matrix is nonsingular
exactly when the corresponding pushed residual is nonsingular. -/
theorem firstPadded_state_iff {Z : Type*} [Fintype Z] [DecidableEq Z]
    (H : Matrix (R ⊕ W) (R ⊕ W) F) (K : Matrix R (R ⊕ W) F)
    (hH : H.transpose = -H) (hL : (rootL K).det ≠ 0) (j : Z → W) :
    ((firstPaddedMatrix H K).submatrix (Sum.map (Sum.map id j) id)
      (Sum.map (Sum.map id j) id)).det ≠ 0 ↔
    ((pushedResidual H K).submatrix j j).det ≠ 0 := by
  let Q := H.submatrix Sum.inl Sum.inl
  let P := H.submatrix Sum.inl Sum.inr
  let D := H.submatrix Sum.inr Sum.inr
  let C := (Matrix.fromRows P (rootU K)).submatrix id j
  let A := (firstPaddedMatrix H K).submatrix (Sum.map (Sum.map id j) id)
      (Sum.map (Sum.map id j) id)
  have hh (i j : R ⊕ W) : H j i = -H i j := congrFun (congrFun hH i) j
  have hshape : A.submatrix (rootShuffle R Z) (rootShuffle R Z) =
      Matrix.fromBlocks (balancedBlock Q (rootL K)) C (-C.transpose) (D.submatrix j j) := by
    ext ((x | x) | x) ((y | y) | y)
    · rfl
    · rfl
    · rfl
    · change K x (.inl y) = -(-K x (.inl y))
      exact (neg_neg _).symm
    · rfl
    · rfl
    · exact hh (.inl y) (.inr (j x))
    · rfl
    · rfl
  have hd : (A.submatrix (rootShuffle R Z) (rootShuffle R Z)).det = A.det :=
    Matrix.det_submatrix_equiv_self _ _
  have hHshape : Matrix.fromBlocks Q P (-P.transpose) D = H := by
    ext (x | x) (y | y)
    · rfl
    · rfl
    · exact (hh (.inl y) (.inr x)).symm
    · rfl
  change A.det ≠ 0 ↔ _
  rw [← hd, hshape]
  have h := balanced_residual_state_iff Q (rootL K) P (rootU K) D hL j
  rw [residual_eq_congruence, hHshape] at h
  exact h

/-- Restrict the optional boundary while keeping both mandatory blocks. -/
def paddedStateMap {Z : Type*} (j : Z → W) :
    (I ⊕ ((R ⊕ Z) ⊕ R)) → (I ⊕ ((R ⊕ W) ⊕ R)) :=
  Sum.map id (Sum.map (Sum.map id j) id)

/-- Determinant nonvanishing on an optional restriction is preserved by the two successive
    Schur eliminations. -/
theorem fullPadded_state_iff {Z : Type*} [Fintype Z] [DecidableEq Z]
    (A : Matrix I I F) (B : Matrix I (R ⊕ W) F) (D : Matrix I R F)
    (H : Matrix (R ⊕ W) (R ⊕ W) F) (K : Matrix R (R ⊕ W) F)
    (hA : A.det ≠ 0) (hsk : A.transpose = -A) (hH : H.transpose = -H)
    (hz : D.transpose * A⁻¹ * D = 0)
    (hL : (rootL (K + D.transpose * A⁻¹ * B)).det ≠ 0) (j : Z → W) :
    ((fullPaddedMatrix A B D H K).submatrix (paddedStateMap (I := I) (R := R) j)
      (paddedStateMap (I := I) (R := R) j)).det ≠ 0 ↔
      ((pushedResidual (H + B.transpose * A⁻¹ * B) (K + D.transpose * A⁻¹ * B)).submatrix j j).det ≠ 0 := by
  let f : ((R ⊕ Z) ⊕ R) → ((R ⊕ W) ⊕ R) := Sum.map (Sum.map id j) id
  let C := Matrix.fromCols B D
  let T := Matrix.fromBlocks H (-K.transpose) K 0
  have hshape : (fullPaddedMatrix A B D H K).submatrix
      (paddedStateMap (I := I) (R := R) j) (paddedStateMap (I := I) (R := R) j) =
      Matrix.fromBlocks A (C.submatrix id f) (-(C.submatrix id f).transpose) (T.submatrix f f) := by
    ext (x | x) (y | y) <;> rfl
  rw [hshape, det_ne_zero_skewSchur_iff _ _ _ hA, ← skewSchur_submatrix,
    first_padded_elimination A B D H K hA hsk hz]
  apply firstPadded_state_iff _ _ _ hL j
  have hC := congruence_preserves_skew B A⁻¹ (transpose_inv_of_skew A hA hsk)
  rw [Matrix.transpose_add, hH, hC, neg_add]

end MMN
