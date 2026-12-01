/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Definitions
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Abel

/-!
Basic algebra and counting lemmas for matching-mimicking networks.
-/

namespace MMN

open scoped BigOperators
open Finset

/-- Tutte's criterion for a perfect matching on the retained vertices. -/
theorem feasible_iff_no_violator {k n : ℕ}
    (G : SimpleGraph (Vertex k n)) (X : Finset (Fin k)) :
    Feasible G X ↔ ∀ B : Set (retained (n := n) X),
      ¬ (G.induce (retained (n := n) X)).IsTutteViolator B := by
  classical
  exact SimpleGraph.tutte

section BalancedBlock

variable {F ι ω : Type*} [Field F] [Fintype ι] [DecidableEq ι]
  [Fintype ω] [DecidableEq ω]

/-- Index the roots by their fixed matching partners. J is the inverse of L. -/
def balancedBlock (Q L : Matrix ι ι F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F :=
  Matrix.fromBlocks Q L (-L.transpose) 0

def balancedInverse (Q J : Matrix ι ι F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F :=
  Matrix.fromBlocks 0 (-J.transpose) J (J * Q * J.transpose)

/-- The two inverse identities for the balanced block, valid for arbitrary `Q`. -/
theorem balanced_inverse (Q L J : Matrix ι ι F)
    (hLJ : L * J = 1) (hJL : J * L = 1) :
    balancedBlock Q L * balancedInverse Q J = 1 ∧
    balancedInverse Q J * balancedBlock Q L = 1 := by
  have htLJ : J.transpose * L.transpose = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using
      congrArg Matrix.transpose hLJ
  have htJL : L.transpose * J.transpose = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using
      congrArg Matrix.transpose hJL
  constructor
  · unfold balancedBlock balancedInverse
    rw [Matrix.fromBlocks_multiply]
    have hc : L * (J * Q * J.transpose) = Q * J.transpose := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hLJ, Matrix.one_mul]
    simp [hc, hLJ, htJL]
  · unfold balancedBlock balancedInverse
    rw [Matrix.fromBlocks_multiply]
    have hc : (J * Q * J.transpose) * L.transpose = J * Q := by
      rw [Matrix.mul_assoc, htLJ, Matrix.mul_one]
    simp [hc, hJL, htLJ]

/-- Residual matrix after eliminating the balanced root block. -/
def residual (J Q : Matrix ι ι F) (P U : Matrix ι ω F)
    (D : Matrix ω ω F) : Matrix ω ω F :=
  D - P.transpose * J.transpose * U + U.transpose * J * P +
    U.transpose * J * Q * J.transpose * U

/-- For fixed J and U the residual is additive in Q, P, D jointly. -/
theorem residual_add (J Q₁ Q₂ : Matrix ι ι F)
    (P₁ P₂ U : Matrix ι ω F) (D₁ D₂ : Matrix ω ω F) :
    residual J (Q₁ + Q₂) (P₁ + P₂) U (D₁ + D₂) =
      residual J Q₁ P₁ U D₁ + residual J Q₂ P₂ U D₂ := by
  simp only [residual, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
  abel

end BalancedBlock

section Budget

/-- For a component D, b counts crossing matching edges, t terminals,
    o is the odd-component indicator. When b=0, o≤t by parity. -/
theorem local_budget (b t o : ℕ) (ho : o ≤ 1)
    (hzero : b = 0 → o ≤ t) : o + (b - 1) ≤ b + t := by
  by_cases hb : b = 0
  · have ht := hzero hb
    omega
  · omega

/-- Sum the component inequalities, where z counts the terminals in B. -/
theorem tutte_budget {C : Type*} (cs : Finset C)
    (b t o : C → ℕ) (h d z k : ℕ)
    (ho : ∀ c ∈ cs, o c ≤ 1)
    (hzero : ∀ c ∈ cs, b c = 0 → o c ≤ t c)
    (hdef : (∑ c ∈ cs, o c) =
      d + 2 * h + (∑ c ∈ cs, b c) + z)
    (ht : (∑ c ∈ cs, t c) + z ≤ k) :
    d + 2 * h + (∑ c ∈ cs, (b c - 1)) ≤ k := by
  have hs : (∑ c ∈ cs, (o c + (b c - 1))) ≤
      ∑ c ∈ cs, (b c + t c) := by
    exact Finset.sum_le_sum (fun c hc => local_budget _ _ _ (ho c hc) (hzero c hc))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  omega

/-- An exceptional component's b is at most twice its excess. -/
theorem exceptional_budget (b : ℕ) (hb : 2 ≤ b) : b ≤ 2 * (b - 1) := by
  omega

/-- The residual dimension and the linear part of the repairer count. -/
theorem residual_budget (k d h σ e : ℕ)
    (hb : d + 2 * h + σ ≤ k) (he : e ≤ 2 * σ) :
    k + 2 * h + 2 * e ≤ 5 * k ∧ h + 2 * σ ≤ 2 * k := by
  constructor <;> omega

end Budget

section SparseRows

variable {F Row Col : Type*} [Field F] [Fintype Col]

/-- Finite row support. The classical instance is used consistently. -/
noncomputable def rowSupport (M : Row → Col → F) (r : Row) : Finset Col := by
  classical
  exact Finset.univ.filter (fun c => M r c ≠ 0)

/-- Every nonzero column meets a spanning subfamily of the rows. -/
theorem sparse_row_bound (M : Row → Col → F) (B : Finset Row)
    (d R : ℕ) (hB : B.card ≤ d)
    (hspan : ∀ r, ∃ a : Row → F, ∀ c,
      M r c = ∑ s ∈ B, a s * M s c)
    (hrows : ∀ r ∈ B, (rowSupport M r).card ≤ R)
    (hcols : ∀ c, ∃ r, M r c ≠ 0) :
    Fintype.card Col ≤ d * R := by
  classical
  have hcover : (Finset.univ : Finset Col) ⊆ B.biUnion (rowSupport M) := by
    intro c hc
    by_contra hn
    obtain ⟨r, hr⟩ := hcols c
    obtain ⟨a, ha⟩ := hspan r
    have hz : ∀ s ∈ B, M s c = 0 := by
      intro s hs
      by_contra hne
      apply hn
      apply Finset.mem_biUnion.mpr
      exact ⟨s, hs, by simp [rowSupport, hne]⟩
    apply hr
    rw [ha c]
    exact Finset.sum_eq_zero (fun s hs => by rw [hz s hs, mul_zero])
  calc
    Fintype.card Col = (Finset.univ : Finset Col).card := by simp
    _ ≤ (B.biUnion (rowSupport M)).card := Finset.card_le_card hcover
    _ ≤ ∑ s ∈ B, (rowSupport M s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ B, R := Finset.sum_le_sum hrows
    _ = B.card * R := by simp
    _ ≤ d * R := Nat.mul_le_mul_right R hB

end SparseRows

end MMN
