/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Complete
import MMN.QuadraticLowerBound
import MMN.ConstructionCost

/-!
# Main theorems

The existence and lower-bound theorems and the construction specifications
for *Polynomial-Size Matching-Mimicking Networks*. The construction
specifications give state preservation, the output vertex bound and counted
matching queries. See `Verification/COST_MODEL.md` for the bit-cost and space
analysis.
-/

namespace MMN

open scoped symmDiff

/-- Theorem 1.1: quartic existence with the explicit bound `vertexBound`. -/
theorem quartic_exists (k n : ℕ) (G : SimpleGraph (Vertex k n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Vertex k m)),
      Equivalent G H ∧ k + m ≤ vertexBound k :=
  mmn k n G

/-- Theorem 1.2: a bipartite input requiring large mimickers among all finite simple graphs. -/
theorem quadratic_lower_bound (k : ℕ) (hk : 4 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Vertex k n)), G.IsBipartite ∧
      ∀ (q : ℕ) (H : SimpleGraph (Vertex k q)), Equivalent G H →
        (k/4 * (k/4) - 2*(k/4)) + (k - 4*(k/4)) ≤ k+q :=
  quadraticLowerBound_paper k hk

/-- Theorem 1.3, first assertion: single-exponential matching query bound. -/
theorem construct_single_exponential {k n : ℕ}
    (oracle : MatchingOracleFamily k) (hok : MatchingOracleFamilyCorrect oracle)
    (G : EdgeListGraph k n) :
    let R := constructOriginal oracle G
    Equivalent G.toGraph R.output.2.toGraph ∧ k+R.output.1 ≤ vertexBound k ∧
      R.calls ≤ initializationBudget k n + (n+k+1)*roundBudget (k+n+k) (2^k) :=
  constructOriginal_exponential_queries oracle hok G

/-- Theorem 1.3, parameter-sensitive assertion, in the original coordinates.
`stateBudget` is exactly the binomial sum `L(k,r)`. -/
theorem construct_parameter_sensitive {k n : ℕ}
    (oracle : MatchingOracleFamily k) (hok : MatchingOracleFamilyCorrect oracle)
    (G : EdgeListGraph k n) (r : ℕ)
    (hr : ∀ X, Feasible G.toGraph X → X.card ≤ r) :
    let R := constructOriginal oracle G
    Equivalent G.toGraph R.output.2.toGraph ∧ k+R.output.1 ≤ vertexBound k ∧
      R.calls ≤ constructionBudget k n r :=
  constructOriginal_spec oracle hok G r hr

/-- The same assertion in coordinates translated by a given feasible state. -/
theorem construct_parameter_sensitive_translated {k n : ℕ}
    (oracle : MatchingOracleFamily k) (hok : MatchingOracleFamilyCorrect oracle)
    (G : EdgeListGraph k n) (Y : Finset (Fin k)) (hY : Feasible G.toGraph Y)
    (r : ℕ) (hr : ∀ X, Feasible G.toGraph X → (X ∆ Y).card ≤ r) :
    let R := constructTranslated oracle G Y
    Equivalent G.toGraph R.output.2.toGraph ∧ k+R.output.1 ≤ vertexBound k ∧
      R.calls ≤ initializationBudget k (n+k) + (n+k+1)*roundBudget (k+n+k) (stateBudget k r) :=
  constructTranslated_spec oracle hok G Y hY r hr

end MMN
