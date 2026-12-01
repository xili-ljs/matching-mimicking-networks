/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.CompressionAlgebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Repair algebra via kernels of skew-symmetric matrices. -/
namespace MMN

section TwoCoordinates
variable {F : Type*} [Field F]

/-- A two by two system with nonzero determinant has trivial kernel. -/
theorem two_coordinates_zero (a b c d s t : F)
    (hdet : a*d-b*c ≠ 0)
    (h₁ : a*s+b*t = 0) (h₂ : c*s+d*t = 0) : s = 0 ∧ t = 0 := by
  have hs : (a*d-b*c)*s = 0 := by linear_combination d*h₁-b*h₂
  have ht : (a*d-b*c)*t = 0 := by linear_combination a*h₂-c*h₁
  exact ⟨(mul_eq_zero.mp hs).resolve_left hdet, (mul_eq_zero.mp ht).resolve_left hdet⟩

/-- A singular two by two system has a nonzero solution. -/
theorem two_coordinates_singular (a b c d : F) (hdet : a*d-b*c = 0) :
    ∃ s t : F, (s ≠ 0 ∨ t ≠ 0) ∧ a*s+b*t = 0 ∧ c*s+d*t = 0 := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · by_cases hc : c = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha], by simp [hc]⟩
      · refine ⟨d, -c, Or.inr (neg_ne_zero.mpr hc), by simp [ha,hb], ?_⟩
        ring
    · refine ⟨b, -a, Or.inl hb, ?_, ?_⟩
      · ring
      · linear_combination -hdet
  · refine ⟨b, -a, Or.inr (neg_ne_zero.mpr ha), ?_, ?_⟩
    · ring
    · linear_combination -hdet

/-- The inhomogeneous system has a solution given by Cramer's rule. -/
theorem two_coordinates_surjective (a b c d : F) (hdet : a*d-b*c ≠ 0)
    (p q : F) : ∃ s t : F, a*s+b*t = p ∧ c*s+d*t = q := by
  refine ⟨(d*p-b*q)/(a*d-b*c), (a*q-c*p)/(a*d-b*c), ?_, ?_⟩
  · field_simp [hdet] <;> ring
  · have hX : d*a - c*b ≠ 0 := by
      have e : d*a - c*b = a*d - b*c := by ring
      rw [e]; exact hdet
    field_simp [hdet, hX]
    ring
end TwoCoordinates

section Border
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Nullspace test for a bordered skew system. The bottom equations encode
    the two last rows, with the sign convention B = [A a b; -ℓ 0 d; -m -d 0]. -/
def BorderFree (A : V →ₗ[F] V) (a b : V) (ℓ m : V →ₗ[F] F) (d : F) : Prop :=
  ∀ v s t, A v + s • a + t • b = 0 → ℓ v = d*t → m v = -d*s →
    v = 0 ∧ s = 0 ∧ t = 0

/-- A working border is injective on the old kernel. -/
theorem border_kernel_separates (A : V →ₗ[F] V) (a b : V)
    (ℓ m : V →ₗ[F] F) (d : F) (h : BorderFree A a b ℓ m d)
    (v : V) (hv : A v = 0) (hl : ℓ v = 0) (hm : m v = 0) : v = 0 := by
  exact (h v 0 0 (by simp [hv]) (by simp [hl]) (by simp [hm])).1

/-- Two independent kernel vectors have nonzero evaluation determinant at
    any working border. -/
theorem border_eval_ne_zero (A : V →ₗ[F] V) (a b x y : V)
    (ℓ m : V →ₗ[F] F) (d : F) (h : BorderFree A a b ℓ m d)
    (hx : A x = 0) (hy : A y = 0)
    (hind : ∀ s t : F, s • x + t • y = 0 → s = 0 ∧ t = 0) :
    ℓ x * m y - ℓ y * m x ≠ 0 := by
  intro hz
  obtain ⟨s,t,hst,h₁,h₂⟩ := two_coordinates_singular (ℓ x) (ℓ y) (m x) (m y) hz
  have hkernel : A (s • x + t • y) = 0 := by simp [hx,hy]
  have hl : ℓ (s • x + t • y) = 0 := by
    simpa [map_add, map_smul, smul_eq_mul, mul_comm] using h₁
  have hm : m (s • x + t • y) = 0 := by
    simpa [map_add, map_smul, smul_eq_mul, mul_comm] using h₂
  have he := hind s t (border_kernel_separates A a b ℓ m d h _ hkernel hl hm)
  exact hst.elim (fun hs => hs he.1) (fun ht => ht he.2)

/-- A working border makes the two independent kernel vectors a basis;
    this avoids a separate dimension/rank-nullity formalization. -/
theorem border_kernel_spans (A : V →ₗ[F] V) (a b x y : V)
    (ℓ m : V →ₗ[F] F) (d : F) (h : BorderFree A a b ℓ m d)
    (hx : A x = 0) (hy : A y = 0)
    (hind : ∀ s t : F, s • x + t • y = 0 → s = 0 ∧ t = 0) :
    ∀ v, A v = 0 → ∃ s t : F, v = s • x + t • y := by
  intro v hv
  have hdet := border_eval_ne_zero A a b x y ℓ m d h hx hy hind
  obtain ⟨s,t,hs,ht⟩ := two_coordinates_surjective (ℓ x) (ℓ y) (m x) (m y) hdet (ℓ v) (m v)
  have h₁ : ℓ (s • x + t • y) = ℓ v := by
    simpa [map_add, map_smul, smul_eq_mul, mul_comm] using hs
  have h₂ : m (s • x + t • y) = m v := by
    simpa [map_add, map_smul, smul_eq_mul, mul_comm] using ht
  have hz := border_kernel_separates A a b ℓ m d h (v - (s • x + t • y))
    (by simp [hv,hx,hy]) (by simp [h₁]) (by simp [h₂])
  exact ⟨s,t,sub_eq_zero.mp hz⟩

/-- Pfaffian-free equivalence. Orthogonality is the direct skew-matrix identity:
    multiply the top block equation by each old kernel vector on the left. -/
theorem border_free_iff (A : V →ₗ[F] V) (a b x y : V)
    (ℓ m : V →ₗ[F] F) (d : F)
    (hx : A x = 0) (hy : A y = 0)
    (hind : ∀ s t : F, s • x + t • y = 0 → s = 0 ∧ t = 0)
    (hspan : ∀ v, A v = 0 → ∃ s t : F, v = s • x + t • y)
    (horth : ∀ z v : V, ∀ s t : F, A z = 0 → A v + s • a + t • b = 0 →
      ℓ z*s + m z*t = 0) :
    BorderFree A a b ℓ m d ↔ ℓ x*m y-ℓ y*m x ≠ 0 := by
  constructor
  · exact fun h => border_eval_ne_zero A a b x y ℓ m d h hx hy hind
  · intro hdet v s t hv hl hm
    have hst := two_coordinates_zero (ℓ x) (m x) (ℓ y) (m y) s t
      (by simpa [mul_comm] using hdet) (horth x v s t hx hv) (horth y v s t hy hv)
    have hv' : A v = 0 := by simpa [hst.1,hst.2] using hv
    obtain ⟨p,q,hv''⟩ := hspan v hv'
    have h₁ : ℓ x*p+ℓ y*q = 0 := by
      simpa [hst.2,hv'',map_add,map_smul,smul_eq_mul,mul_comm] using hl
    have h₂ : m x*p+m y*q = 0 := by
      simpa [hst.1,hv'',map_add,map_smul,smul_eq_mul,mul_comm] using hm
    have hpq := two_coordinates_zero (ℓ x) (ℓ y) (m x) (m y) p q hdet h₁ h₂
    exact ⟨by simp [hv'',hpq.1,hpq.2],hst.1,hst.2⟩
end Border

section RepairFactorization
open scoped BigOperators
variable {F W Row Col : Type*} [Field F] [Fintype W] [LinearOrder W]
    [Fintype Row] [Fintype Col]

/-- Bilinear evaluation against a and b, viewed as a linear functional of
    the matrix A. -/
noncomputable def pairEval (a b : W → F) : Matrix W W F →ₗ[F] F where
  toFun A := ∑ i, ∑ j, A i j * a i * b j
  map_add' := by
    intro A B
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c A
    simp [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The skew-symmetric outer-product difference with entries `x i * y j - y i * x j` has
    rank at most two. -/
def wedgeRow (x y : W → F) : Matrix W W F := fun i j => x i*y j-y i*x j

theorem wedgeRow_skew (x y : W → F) : (wedgeRow x y).transpose = -wedgeRow x y := by
  ext i j
  change x j*y i-y j*x i = -(x i*y j-y i*x j)
  ring

theorem pairEval_wedgeRow (a b x y : W → F) :
    pairEval a b (wedgeRow x y) =
      (∑ i, x i*a i)*(∑ j, y j*b j) - (∑ i, y i*a i)*(∑ j, x j*b j) := by
  have h1 : (∑ i, ∑ j, x i*y j*a i*b j) = (∑ i, x i*a i)*(∑ j, y j*b j) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : (∑ i, ∑ j, y i*x j*a i*b j) = (∑ i, y i*a i)*(∑ j, x j*b j) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change (∑ i, ∑ j, (x i*y j-y i*x j) * a i * b j) =
    (∑ i, x i*a i)*(∑ j, y j*b j) - (∑ i, y i*a i)*(∑ j, x j*b j)
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [h1, h2]

/-- Bound the number of nonzero columns by selecting a spanning subfamily of
    rows in skew coordinates. Every nonzero column meets one selected row,
    and each selected row meets at most `R` columns. -/
theorem sparse_skew_evaluation_bound (A : Row → Matrix W W F)
    (a b : Col → W → F) (R : ℕ) (h2 : (2 : F) ≠ 0)
    (hskew : ∀ r, (A r).transpose = -A r)
    (hrows : ∀ r, (rowSupport (fun r c => pairEval (a c) (b c) (A r)) r).card ≤ R)
    (hcols : ∀ c, ∃ r, pairEval (a c) (b c) (A r) ≠ 0) :
    Fintype.card Col ≤ (Fintype.card W).choose 2 * R := by
  classical
  let u : Row → UpperPair W → F := fun r => upperCoordinates (A r)
  obtain ⟨B,hB,hspan⟩ := small_spanning_subfamily (F := F) u
  let M : Row → Col → F := fun r c => pairEval (a c) (b c) (A r)
  have hcard : B.card ≤ (Fintype.card W).choose 2 :=
    (by simpa using hB : B.card ≤ Fintype.card (UpperPair W)).trans (card_upperPair_le W)
  apply sparse_row_bound M B ((Fintype.card W).choose 2) R hcard _ (fun r _ => hrows r) hcols
  intro r
  obtain ⟨coef,hcoef⟩ := hspan r
  refine ⟨coef,fun c => ?_⟩
  let L := (pairEval (a c) (b c)).comp (skewFromUpperLinear (F := F) (W := W))
  have hL (s : Row) : L (u s) = M s c := by
    change pairEval (a c) (b c) (skewFromUpper (upperCoordinates (A s))) = _
    simpa [M] using congrArg (pairEval (a c) (b c))
      (skewFromUpper_upperCoordinates (A s) h2 (hskew s))
  have hh := congrArg L hcoef
  simpa only [map_sum,map_smul,hL,smul_eq_mul] using hh.symm
end RepairFactorization

end MMN
