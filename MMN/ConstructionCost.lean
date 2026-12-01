/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Construction
import Mathlib.Tactic.Linarith

/-!
# Matching-query budgets

Combine the initialization and reduction-round bounds with the binomial state budget.
-/

namespace MMN
open scoped symmDiff

variable {k n r : ℕ}

theorem roundBudget_mono_states (N : ℕ) {L L' : ℕ} (h : L ≤ L') :
    roundBudget N L ≤ roundBudget N L' := by
  unfold roundBudget
  gcongr

theorem constructionBudget_le_exponential (k n r : ℕ) :
    constructionBudget k n r ≤ initializationBudget k n +
      (n+k+1)*roundBudget (k+n+k) (2^k) := by
  unfold constructionBudget
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (roundBudget_mono_states _ (stateBudget_le_exponential k r))) _

theorem constructionBudget_le_parameter (k n r : ℕ) (hk : 2 ≤ k) :
    constructionBudget k n r ≤ initializationBudget k n +
      (n+k+1)*roundBudget (k+n+k) (2*k^(r+2)) := by
  unfold constructionBudget
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (roundBudget_mono_states _ (stateBudget_le_polynomial k r hk))) _

/-- Explicit polynomial coefficient in the number of state tests. -/
theorem roundBudget_le (N L : ℕ) : roundBudget N L ≤ 4*(N+1)*(N+1)*(L+1) := by
  unfold roundBudget
  -- Expanding both expressions leaves a sum of nonnegative monomials.
  nlinarith only [Nat.zero_le N,Nat.zero_le L,Nat.zero_le (N*L),
    Nat.zero_le (N*N*L),Nat.zero_le (N*N)]

/-- End-to-end state preservation and vertex bound, with an exponential bound
on the number of calls to a correct perfect-matching decision routine. -/
theorem constructOriginal_exponential_queries (oracle : MatchingOracleFamily k)
    (hok : MatchingOracleFamilyCorrect oracle) (G : EdgeListGraph k n) :
    let R := constructOriginal oracle G
    Equivalent G.toGraph R.output.2.toGraph ∧ k+R.output.1 ≤ vertexBound k ∧
      R.calls ≤ initializationBudget k n + (n+k+1)*roundBudget (k+n+k) (2^k) := by
  obtain ⟨he,hs,hc⟩ := constructOriginal_spec oracle hok G k
    (fun X _ => by simpa using Finset.card_le_univ X)
  exact ⟨he,hs,hc.trans (constructionBudget_le_exponential k n k)⟩

/-- Parameter-sensitive call count in the original coordinates. -/
theorem constructOriginal_parameter_queries (oracle : MatchingOracleFamily k)
    (hok : MatchingOracleFamilyCorrect oracle) (G : EdgeListGraph k n)
    (r : ℕ) (hr : ∀ X, Feasible G.toGraph X → X.card ≤ r) (hk : 2 ≤ k) :
    let R := constructOriginal oracle G
    Equivalent G.toGraph R.output.2.toGraph ∧ k+R.output.1 ≤ vertexBound k ∧
      R.calls ≤ initializationBudget k n + (n+k+1)*roundBudget (k+n+k) (2*k^(r+2)) := by
  obtain ⟨he,hs,hc⟩ := constructOriginal_spec oracle hok G r hr
  exact ⟨he,hs,hc.trans (constructionBudget_le_parameter k n r hk)⟩

/-- The same state-enumeration bound in the supplied flip coordinates. -/
theorem constructTranslated_parameter_queries (oracle : MatchingOracleFamily k)
    (hok : MatchingOracleFamilyCorrect oracle) (G : EdgeListGraph k n)
    (Y : Finset (Fin k)) (hY : Feasible G.toGraph Y)
    (r : ℕ) (hr : ∀ X, Feasible G.toGraph X → (X ∆ Y).card ≤ r) (hk : 2 ≤ k) :
    let R := constructTranslated oracle G Y
    Equivalent G.toGraph R.output.2.toGraph ∧ k+R.output.1 ≤ vertexBound k ∧
      R.calls ≤ initializationBudget k (n+k) + (n+k+1)*roundBudget (k+n+k) (2*k^(r+2)) := by
  obtain ⟨he,hs,hc⟩ := constructTranslated_spec oracle hok G Y hY r hr
  exact ⟨he,hs,hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (roundBudget_mono_states _ (stateBudget_le_polynomial k r hk))) _)⟩

/-- Remove loops and repeated oriented records from an input edge list.
The representation contains at most one entry per ordered vertex pair. -/
def canonicalEdgeList (G : EdgeListGraph k n) : EdgeListGraph k n :=
  fromAdjacency G.adjacent

theorem canonicalEdgeList_toGraph (G : EdgeListGraph k n) :
    (canonicalEdgeList G).toGraph = G.toGraph := by
  ext x y
  rw [canonicalEdgeList,fromAdjacency_adj]
  simp only [EdgeListGraph.adjacent_eq_true]
  constructor
  · rintro ⟨_,h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨h.ne,Or.inl h⟩

theorem canonicalEdgeList_length_le (G : EdgeListGraph k n) :
    (canonicalEdgeList G).edges.length ≤ (k+n)*(k+n) := by
  unfold canonicalEdgeList fromAdjacency
  exact (List.length_filter_le ..).trans (le_of_eq (EdgeListGraph.edgeCandidates_length k n))

/-- A uniform bound of `6*m^3*(L+1)` matching queries when `k+n+k+1 ≤ m`. -/
theorem queryBudget_le (k n L m : ℕ) (hm : k+n+k+1 ≤ m) :
    initializationBudget k n + (n+k+1)*roundBudget (k+n+k) L ≤
      6*m*m*m*(L+1) := by
  have h₁ : k+1 ≤ m := by omega
  have h₂ : k+n+k ≤ m := by omega
  have h₃ : n+k+1 ≤ m := by omega
  have hi : initializationBudget k n ≤ m+m*m := by
    unfold initializationBudget
    exact Nat.add_le_add h₁ (Nat.mul_le_mul h₂ h₂)
  have hround : roundBudget (k+n+k) L ≤ 4*m*m*(L+1) :=
    (roundBudget_le (k+n+k) L).trans (by gcongr <;> omega)
  have h := Nat.add_le_add hi (Nat.mul_le_mul h₃ hround)
  apply h.trans
  have hm₁ : 1 ≤ m := by omega
  have h₄ : m ≤ m*m := by simpa using Nat.mul_le_mul_left m hm₁
  have h₅ : m*m ≤ m*m*m := by simpa using Nat.mul_le_mul_left (m*m) hm₁
  have h₆ : m*m*m ≤ m*m*m*(L+1) := by
    simpa using Nat.mul_le_mul_left (m*m*m) (Nat.succ_le_succ (Nat.zero_le L))
  nlinarith only [h₄,h₅,h₆]

theorem constructionBudget_cubic_coefficient (k n r : ℕ) :
    constructionBudget k n r ≤ 6*(k+n+k+1)*(k+n+k+1)*(k+n+k+1)*(stateBudget k r+1) := by
  unfold constructionBudget
  exact queryBudget_le k n (stateBudget k r) _ le_rfl

open scoped symmDiff in
theorem constructTranslated_cubic_queries {k : ℕ} (oracle : MatchingOracleFamily k)
    (hok : MatchingOracleFamilyCorrect oracle) {n : ℕ} (G : EdgeListGraph k n)
    (Y : Finset (Fin k)) (hY : Feasible G.toGraph Y) (r : ℕ)
    (hr : ∀ X, Feasible G.toGraph X → (X ∆ Y).card ≤ r) :
    (constructTranslated oracle G Y).calls ≤
      6*(k+(n+k)+k+1)*(k+(n+k)+k+1)*(k+(n+k)+k+1)*(stateBudget k r+1) := by
  obtain ⟨_,_,hc⟩ := constructTranslated_spec oracle hok G Y hY r hr
  have hb : initializationBudget k (n+k) + (n+k+1)*roundBudget (k+n+k) (stateBudget k r) ≤
      initializationBudget k (n+k) + ((n+k)+k+1)*roundBudget (k+(n+k)+k) (stateBudget k r) := by
    unfold roundBudget
    gcongr <;> omega
  exact hc.trans (hb.trans (queryBudget_le k (n+k) (stateBudget k r) _ le_rfl))

end MMN
