/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.StateGrowth
import MMN.PairWitnessSearch
import MMN.SafePairDeletion
import Mathlib.Tactic.GCongr

/-!
# One reduction round

Saturate an oversized normalized graph, scan its matched pairs, and either delete a safe
pair or search for an equivalent single-block replacement.
-/

namespace MMN
open EdgeListGraph
open scoped symmDiff

variable {k n : ℕ}

def internalBound (k : ℕ) : ℕ := 2 * (k.choose 2 * repairBound k)

/-- Execute a reduction of an oversized normalized graph. The recorded cost
counts perfect matching decision queries, including candidate comparisons. -/
def reduceLarge (oracle : MatchingOracleFamily k) (G : EdgeListGraph k n)
    {p : ℕ} (e : Fin p × Bool ≃ Fin n) (Y : Finset (Fin k)) (r : ℕ) : RootSearchResult k :=
  let b := min k (r+2)
  let R := saturateGraph (stateOracleOf (oracle n)) Y b G
  match scanMatchedPairs R e with
  | .safePair f =>
    let H := deleteInternalPair R.graph (e (f,false)) (e (f,true))
    ⟨some ⟨_,H⟩,2*R.tests⟩
  | .witnesses xs =>
    let W := searchRepairs (repairOracleOf (oracle n) R.graph e) (repairBound k) xs
    match W.state with
    | none => ⟨none,2*R.tests+W.calls⟩
    | some X =>
      let C := completeState (oracle n) (retainedVertices X) R.graph
      let A := searchRootCandidates oracle R.graph Y b
        (completedRootCandidates C.graph (retainedVertices X))
      ⟨A.next,2*R.tests+W.calls+C.calls+A.calls⟩

def roundBudget (N L : ℕ) : ℕ :=
  N*N + (2*(N*N*L) + N*N + (N*N + N*(N+2*L)))

theorem roundBudget_mono {N M L : ℕ} (h : N ≤ M) : roundBudget N L ≤ roundBudget M L := by
  unfold roundBudget
  gcongr

/-- For an oversized normalized graph satisfying the state cap, one round returns an
    equivalent graph with at least two fewer internal vertices, within the stated query
    budget. -/
theorem reduceLarge_spec (oracle : MatchingOracleFamily k) (hok : MatchingOracleFamilyCorrect oracle)
    (G : EdgeListGraph k n) {p : ℕ} (e : Fin p × Bool ≃ Fin n)
    (Y : Finset (Fin k)) (r : ℕ) (hnorm : Feasible G.toGraph ∅)
    (hcap : StateCap G Y r)
    (hedge : ∀ f, G.toGraph.Adj (.inr (e (f,false))) (.inr (e (f,true))))
    (hlarge : k.choose 2 * repairBound k < p) :
    (∃ H, (reduceLarge oracle G e Y r).next = some H ∧ H.1+2 ≤ n ∧
      Equivalent G.toGraph H.2.toGraph) ∧
    (reduceLarge oracle G e Y r).calls ≤
      2*((k+n)*(k+n)*stateBudget k r) + (k+n)*(k+n) +
        ((k+n)*(k+n)+(k+n)*(k+n+2*stateBudget k r)) := by
  let b := min k (r+2)
  let R := saturateGraph (stateOracleOf (oracle n)) Y b G
  have hs : SaturationSpec G (edgeCandidates k n) R :=
    saturateGraph_spec_bounded oracle hok G Y r ⟨∅,hnorm⟩ hcap
  have ht : R.tests ≤ (k+n)*(k+n)*stateBudget k r := saturateGraph_tests_le _ Y r G
  have hp : p ≤ k+n := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
    omega
  cases hscan : scanMatchedPairs R e with
  | safePair f =>
    let i := e (f,false)
    let j := e (f,true)
    let H := deleteInternalPair R.graph i j
    have ha := hs.le_graph (hedge f)
    have hc := scanMatchedPairs_safe G R hs e f hscan
    have hdel := feasible_deleteInternalPair R.graph i j ha hc
    constructor
    · refine ⟨⟨_,H⟩,?_,?_,fun X => (hs.equivalent X).trans (hdel X)⟩
      · simp [reduceLarge,b,R,hscan,H,i,j]
      · exact (pairKeep_card i j (fun h => ha.ne (congrArg Sum.inr h))).le
    · have ht' := Nat.mul_le_mul_left 2 ht
      simp only [reduceLarge,b,R,hscan] at ht' ⊢
      omega
  | witnesses xs =>
    let W := searchRepairs (repairOracleOf (oracle n) R.graph e) (repairBound k) xs
    obtain ⟨⟨X,hX,hbad,hrepair⟩,hW⟩ := scanMatchedPairs_repair_search R hs e hnorm hedge
      hlarge xs hscan (repairOracleOf (oracle n) R.graph e) (repairOracleOf_correct (oracle n) (hok n) R.graph e)
    have hWX : W.state = some X := hX
    have hcapR : StateCap R.graph Y b := by
      intro Z hZ
      have hz := hcap Z ((hs.equivalent (Z ∆ Y)).mpr hZ)
      exact le_min (by simpa using Finset.card_le_univ Z) (by omega)
    let C := completeState (oracle n) (retainedVertices X) R.graph
    let A := searchRootCandidates oracle R.graph Y b (completedRootCandidates C.graph (retainedVertices X))
    obtain ⟨⟨H,hH,hsize,he⟩,hC⟩ := search_completed_candidates oracle hok R.graph e
      (fun f => hs.le_graph (hedge f)) X Y b hcapR hbad hrepair
    have hbudget : stateLeaves k b = stateBudget k r := by
      simpa only [b, stateBudget] using stateLeaves_eq_choosePrefix k b
    have hCA : C.calls+A.calls ≤ (k+n)*(k+n)+(k+n)*(k+n+2*stateBudget k r) := by
      simpa only [hbudget] using hC
    constructor
    · refine ⟨H,?_,hsize,fun Z => (hs.equivalent Z).trans (he Z)⟩
      have hH' : A.next = some H := hH
      simpa [reduceLarge,b,R,hscan,W,hWX,C,A] using hH'
    · have hW' : W.calls ≤ (k+n)*(k+n) := hW.trans (Nat.mul_le_mul hp hp)
      have ht' := Nat.mul_le_mul_left 2 ht
      simp only [reduceLarge,b,R,hscan,W,hWX,C,A] at ht' hW' hCA ⊢
      omega

end MMN
