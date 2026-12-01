/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.ComponentElimination
import Mathlib.Algebra.BigOperators.Option

/-!
# Selection of component contributions

Select a small family of contributions in the boundary residual while retaining the
background.
-/

namespace MMN
open Matrix
open scoped BigOperators

variable {F I U R W C : Type*} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] [Fintype R] [Fintype C] [DecidableEq C]

/-- Rescale component rows on a fixed ambient index type. Zero means that
all couplings of that component are removed, not that its internal block
has been made singular. -/
noncomputable def weightedRows (label : I → C) (a : C → F) (B : Matrix I U F) :
    Matrix I U F := ∑ c, a c • componentRows label c B

theorem weightedRows_apply (label : I → C) (a : C → F) (B : Matrix I U F)
    (i : I) (j : U) : weightedRows label a B i j = a (label i) * B i j := by
  classical
  simp only [weightedRows, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, componentRows]
  rw [Finset.sum_eq_single (label i)]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

theorem weightedRows_one (label : I → C) (B : Matrix I U F) :
    weightedRows label (fun _ => 1) B = B := by
  ext i j
  rw [weightedRows_apply, one_mul]

/-- Global bilinear identity for independently scaled, mutually orthogonal
component rows. This is what permits all components to be treated together. -/
theorem weightedRows_contribution (label : I → C) (J : Matrix I I F)
    (hz : ∀ i j, label i ≠ label j → J i j = 0)
    (a b : C → F) (B : Matrix I U F) (D : Matrix I R F) :
    (weightedRows label a B).transpose * J * weightedRows label b D =
      ∑ c, (a c * b c) • ((componentRows label c B).transpose * J * componentRows label c D) := by
  classical
  unfold weightedRows
  rw [Matrix.transpose_sum, Matrix.sum_mul, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [Matrix.mul_sum, Finset.sum_eq_single c]
  · simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
  · intro d _ hd
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      componentRows_cross_zero label J hz B D hd.symm, smul_zero]
  · simp

/-- A single-root component has zero root-root contribution. Every other
root column of its masked coupling is zero, and skewness kills its diagonal.
The background component (label none) has no root column at all. -/
theorem single_root_contribution_zero [DecidableEq R]
    (label : I → Option R) (J : Matrix I I F) (D : Matrix I R F)
    (hJ : J.transpose = -J) (h2 : (2 : F) ≠ 0)
    (hD : ∀ i r, label i ≠ some r → D i r = 0) (c : Option R) :
    (componentRows label c D).transpose * J * componentRows label c D = 0 := by
  let M := componentRows label c D
  have hcol (r : R) (hr : c ≠ some r) : ∀ i, M i r = 0 := by
    intro i
    by_cases hi : label i = c
    · have hn : label i ≠ some r := fun h => hr (hi.symm.trans h)
      simp [M, componentRows, hi, hD i r hn]
    · simp [M, componentRows, hi]
  have hs := congruence_preserves_skew M J hJ
  change M.transpose * J * M = 0
  ext r s
  by_cases hrs : r = s
  · subst s
    have he := congrFun (congrFun hs r) r
    change (M.transpose * J * M) r r = -(M.transpose * J * M) r r at he
    have hzero : 2 * (M.transpose * J * M) r r = 0 := by linear_combination he
    exact (mul_eq_zero.mp hzero).resolve_left h2
  · by_cases hr : c = some r
    · have hne : c ≠ some s := fun h => hrs (Option.some.inj (hr.symm.trans h))
      simp only [Matrix.mul_apply, hcol s hne, mul_zero, Finset.sum_const_zero, Matrix.zero_apply]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, hcol r hr, zero_mul,
        Finset.sum_const_zero, Matrix.zero_apply]

/-- The padded direct root-to-boundary block puts back precisely the cross
coupling lost by rescaling. With reciprocal nonzero scales its correction
is zero, while for an omitted component it is its whole old coupling. -/
noncomputable def paddedDirect (label : I → C) (J : Matrix I I F)
    (a b : C → F) (B : Matrix I U F) (D : Matrix I R F) (H : Matrix R U F) :
    Matrix R U F := H + ∑ c, (1 - b c * a c) •
      ((componentRows label c D).transpose * J * componentRows label c B)

theorem paddedDirect_coupling (label : I → C) (J : Matrix I I F)
    (hz : ∀ i j, label i ≠ label j → J i j = 0)
    (a b : C → F) (B : Matrix I U F) (D : Matrix I R F) (H : Matrix R U F) :
    paddedDirect label J a b B D H +
      (weightedRows label b D).transpose * J * weightedRows label a B = H + D.transpose * J * B := by
  rw [weightedRows_contribution label J hz, componentRows_contribution_sum label J hz D B]
  unfold paddedDirect
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [← add_smul, sub_add_cancel, one_smul]

/-- The root-root block remains zero under arbitrary component scalings. -/
theorem weighted_single_root_zero [DecidableEq R]
    (label : I → Option R) (J : Matrix I I F)
    (hz : ∀ i j, label i ≠ label j → J i j = 0)
    (D : Matrix I R F) (hJ : J.transpose = -J) (h2 : (2 : F) ≠ 0)
    (hD : ∀ i r, label i ≠ some r → D i r = 0) (b : Option R → F) :
    (weightedRows label b D).transpose * J * weightedRows label b D = 0 := by
  rw [weightedRows_contribution label J hz]
  simp only [single_root_contribution_zero label J D hJ h2 hD, smul_zero, Finset.sum_const_zero]

/-- The Option index reserves one distinguished unscaled background block. -/
theorem sum_option_split {A : Type*} [AddCommMonoid A] [Fintype R] (g : Option R → A) :
    (∑ c, g c) = g none + ∑ r, g (some r) := by
  classical
  have h : (Finset.univ : Finset (Option R)) = Finset.insertNone (Finset.univ : Finset R) := by
    ext c
    cases c <;> simp
  rw [h, Finset.sum_insertNone]

section Selection
variable [IsAlgClosed F] [Fintype R] [DecidableEq R]
  [Fintype U] [DecidableEq U] [Fintype W] [LinearOrder W]

/-- Keep the background (label `none`) and select the other components in the pushed
    residual space. Omitted components have zero boundary coupling. -/
theorem select_padded_components (label : I → Option R) (J : Matrix I I F)
    (hz : ∀ i j, label i ≠ label j → J i j = 0)
    (B : Matrix I U F) (E : Matrix U W F) (H : Matrix U U F)
    (hJ : J.transpose = -J) (h2 : (2 : F) ≠ 0) :
    ∃ S : Finset R, S.card ≤ (Fintype.card W).choose 2 ∧
      ∃ a : R → F, (∀ r ∈ S, a r ≠ 0) ∧
      let scale : Option R → F := fun c => match c with
        | none => 1
        | some r => if r ∈ S then a r else 0
      let B' := weightedRows label scale B
      E.transpose * (H + B.transpose * J * B) * E =
        E.transpose * (H + B'.transpose * J * B') * E := by
  classical
  let A (r : R) := (componentRows label (some r) B).transpose * J *
    componentRows label (some r) B
  have hA (r : R) : (A r).transpose = -A r :=
    congruence_preserves_skew _ J hJ
  obtain ⟨S,hS,a,ha,heq⟩ := square_scaled_component_basis E A h2 hA
  refine ⟨S,hS,a,ha,?_⟩
  dsimp only
  let scale : Option R → F := fun c => match c with
    | none => 1
    | some r => if r ∈ S then a r else 0
  change E.transpose * (H + B.transpose * J * B) * E =
    E.transpose * (H + (weightedRows label scale B).transpose * J * weightedRows label scale B) * E
  rw [weightedRows_contribution label J hz, componentRows_contribution_sum label J hz B B]
  rw [sum_option_split, sum_option_split]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  have hsum : (∑ r, (scale (some r) * scale (some r)) • (E.transpose * A r * E)) =
      ∑ r ∈ S, (a r)^2 • (E.transpose * A r * E) := by
    calc
      _ = ∑ r, if r ∈ S then (a r)^2 • (E.transpose * A r * E) else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        by_cases hr : r ∈ S <;> simp [scale, hr, pow_two]
      _ = _ := by rw [← Finset.sum_filter]; simp
  have hselected : (∑ r, E.transpose * A r * E) =
      ∑ r, (scale (some r) * scale (some r)) • (E.transpose * A r * E) :=
    heq.trans hsum.symm
  simp only [show scale none = 1 from rfl, one_mul, one_smul]
  -- Both sides have precisely the same background summand.
  change E.transpose * H * E + (E.transpose *
      ((componentRows label none B).transpose * J * componentRows label none B) * E +
      ∑ r, E.transpose * A r * E) =
    E.transpose * H * E + (E.transpose *
      ((componentRows label none B).transpose * J * componentRows label none B) * E +
      ∑ r, (scale (some r) * scale (some r)) • (E.transpose * A r * E))
  rw [hselected]

end Selection
end MMN
