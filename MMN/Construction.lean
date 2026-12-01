/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.ConstructionLoop

/-!
# Construction in two terminal coordinate systems

Both algorithms normalize by a feasible state. The comparison center is chosen to
enumerate either the original states or states translated by the supplied feasible
state.
-/

namespace MMN
open scoped symmDiff

set_option maxHeartbeats 1000000

variable {k n : ℕ}

structure ConstructionResult (k : ℕ) where
  output : GraphWithSize k
  calls : ℕ

/-- The empty state family is represented by an isolated internal vertex. -/
def emptyFamilyGraph (k : ℕ) : GraphWithSize k := ⟨1,⟨[]⟩⟩

theorem emptyFamilyGraph_infeasible (X : Finset (Fin k)) :
    ¬ Feasible (emptyFamilyGraph k).2.toGraph X := by
  rw [feasible_iff_matchingOn]
  rintro ⟨f,_,hf⟩
  have h := (hf (.inr (0 : Fin 1)) trivial).1
  simp only [emptyFamilyGraph, EdgeListGraph.toGraph] at h
  rcases h.2 with h1 | h1
  · exact absurd h1 List.not_mem_nil
  · exact absurd h1 List.not_mem_nil

theorem emptyFamilyGraph_size (k : ℕ) : k+(emptyFamilyGraph k).1 ≤ vertexBound k := by
  by_cases hk : k = 0
  · simp [vertexBound,emptyFamilyGraph,hk]
  · have hk' : 0 < k := Nat.pos_of_ne_zero hk
    simp only [vertexBound,hk,if_false,emptyFamilyGraph]
    omega

/-- Reduce a normalized graph using comparison center `Z`, then flip `Y`
to recover the original terminal coordinates. -/
def finishConstruction (oracle : MatchingOracleFamily k) (K : GraphWithSize k)
    (Y Z : Finset (Fin k)) (r : ℕ) : ConstructionResult k :=
  let A := reduceNormalized oracle Z r K
  let H := flipEdgeListSet A.output.2 Y
  ⟨⟨_,H⟩,A.calls⟩

theorem finishConstruction_spec (oracle : MatchingOracleFamily k) (hok : MatchingOracleFamilyCorrect oracle)
    (G : EdgeListGraph k n) (K : GraphWithSize k) (Y Z : Finset (Fin k)) (r : ℕ)
    (hY : Feasible G.toGraph Y)
    (hflip : ∀ X, Feasible K.2.toGraph X ↔ Feasible G.toGraph (X ∆ Y))
    (hcap : StateCap K.2 Z r) :
    let R := finishConstruction oracle K Y Z r
    Equivalent G.toGraph R.output.2.toGraph ∧ k+R.output.1 ≤ vertexBound k ∧
      R.calls ≤ (K.1+1)*roundBudget (k+K.1) (stateBudget k r) := by
  have hnorm : Feasible K.2.toGraph ∅ := (hflip ∅).mpr (by
    rw [show (∅ : Finset (Fin k)) ∆ Y = Y from by simp]
    exact hY)
  let A := reduceNormalized oracle Z r K
  obtain ⟨he,hsize,_,_,hc⟩ := reduceNormalized_spec oracle hok Z r K hnorm hcap
  refine ⟨?_,?_,hc⟩
  · intro X
    change Feasible G.toGraph X ↔ Feasible (flipEdgeListSet A.output.2 Y).toGraph X
    rw [feasible_flipEdgeListSet,← he (X ∆ Y),hflip,symmDiff_symmDiff_cancel_right]
  · change k+(A.output.1+Y.sort.length) ≤ vertexBound k
    have hy : Y.card ≤ k := by simpa using Finset.card_le_univ Y
    have hl : Y.sort.length = Y.card := by simp
    dsimp only [A] at hsize ⊢
    by_cases hk : k = 0
    · subst k
      have hA0 : (reduceNormalized oracle Z r K).output.1 = 0 := by
        have h := hsize
        unfold internalBound at h
        norm_num at h
        omega
      have hYcard : Y.card = 0 := by
        have hy : Y.card ≤ 0 := by simpa using Finset.card_le_univ Y
        omega
      have hYlen : Y.sort.length = 0 := by rw [hl, hYcard]
      simp [vertexBound, hA0, hYcard, hYlen]
    · simp only [vertexBound,hk,if_false]
      unfold internalBound at hsize
      rw [Nat.mul_assoc]
      omega

/-- Maximum size in the original coordinates is a cap in the normalized graph
when the enumeration coordinates are translated by the same flip set. -/
theorem originalStateCap (G : EdgeListGraph k n) (Y : Finset (Fin k))
    (r : ℕ) (hr : ∀ X, Feasible G.toGraph X → X.card ≤ r) :
    StateCap (flipEdgeListSet G Y) Y r := by
  intro Z hz
  apply hr Z
  have hh := (feasible_flipEdgeListSet G Y (Z ∆ Y)).mp hz
  simpa only [symmDiff_symmDiff_cancel_right] using hh

private theorem roundBudget_mono_budget (N : ℕ) {L L' : ℕ} (h : L ≤ L') :
    roundBudget N L ≤ roundBudget N L' := by
  unfold roundBudget
  gcongr

/-- The original-coordinate version requires only one maximum-state search. -/
def constructOriginal (oracle : MatchingOracleFamily k) (G : EdgeListGraph k n) : ConstructionResult k :=
  let I := findInitialState oracle G
  match I.state with
  | none => ⟨emptyFamilyGraph k,I.calls⟩
  | some Y =>
    let K := flipEdgeListSet G Y
    let R := finishConstruction oracle ⟨_,K⟩ Y Y Y.card
    ⟨R.output,I.calls+R.calls⟩

def initializationBudget (k n : ℕ) : ℕ := k+1+(k+n+k)*(k+n+k)

def constructionBudget (k n r : ℕ) : ℕ :=
  initializationBudget k n + (n+k+1)*roundBudget (k+n+k) (stateBudget k r)

theorem constructOriginal_spec (oracle : MatchingOracleFamily k) (hok : MatchingOracleFamilyCorrect oracle)
    (G : EdgeListGraph k n) (r : ℕ) (hr : ∀ X, Feasible G.toGraph X → X.card ≤ r) :
    let R := constructOriginal oracle G
    Equivalent G.toGraph R.output.2.toGraph ∧ k+R.output.1 ≤ vertexBound k ∧
      R.calls ≤ constructionBudget k n r := by
  let I := findInitialState oracle G
  have hs := findInitialState_spec oracle hok G
  have hi : I.calls ≤ initializationBudget k n := findInitialState_calls_le oracle G
  cases hI : I.state with
  | none =>
    have hI' : (findInitialState oracle G).state = none := hI
    rw [hI'] at hs
    have he : Equivalent G.toGraph (emptyFamilyGraph k).2.toGraph :=
      fun X => iff_of_false (hs X) (emptyFamilyGraph_infeasible X)
    delta constructOriginal
    dsimp only
    rw [hI']
    exact ⟨he,emptyFamilyGraph_size k,hi.trans (Nat.le_add_right _ _)⟩
  | some Y =>
    have hI' : (findInitialState oracle G).state = some Y := hI
    rw [hI'] at hs
    let K := flipEdgeListSet G Y
    let A := finishConstruction oracle ⟨_,K⟩ Y Y Y.card
    have hcap := originalStateCap G Y Y.card hs.2
    obtain ⟨he,hsize,hc⟩ := finishConstruction_spec oracle hok G ⟨_,K⟩ Y Y Y.card
      hs.1 (feasible_flipEdgeListSet G Y) hcap
    have hY := hr Y hs.1
    have hn : n+Y.sort.length ≤ n+k := by
      have hcard : Y.card ≤ k := by simpa using Finset.card_le_univ Y
      simpa using Nat.add_le_add_left hcard n
    have hL : stateBudget k Y.card ≤ stateBudget k r := by
      unfold stateBudget
      exact choosePrefix_mono k (min_le_min_left k (Nat.add_le_add_right hY 2))
    have hb : roundBudget (k+(n+Y.sort.length)) (stateBudget k Y.card) ≤
        roundBudget (k+n+k) (stateBudget k r) :=
      (roundBudget_mono (by omega : k+(n+Y.sort.length) ≤ k+n+k)).trans
        (roundBudget_mono_budget (k+n+k) hL)
    have hf : n+Y.sort.length+1 ≤ n+k+1 := Nat.add_le_add_right hn 1
    have hc' := hc.trans (Nat.mul_le_mul hf hb)
    delta constructOriginal
    dsimp only
    rw [hI']
    exact ⟨he,hsize,Nat.add_le_add hi hc'⟩

/-- For a supplied feasible flip set Y, search the normalized graph for its
maximum state. This realizes the parameter max |X △ Y|, not max |X|. -/
def constructTranslated (oracle : MatchingOracleFamily k) (G : EdgeListGraph k n)
    (Y : Finset (Fin k)) : ConstructionResult k :=
  let K := flipEdgeListSet G Y
  let I := findInitialState oracle K
  match I.state with
  | none => ⟨emptyFamilyGraph k,I.calls⟩
  | some U =>
    let R := finishConstruction oracle ⟨_,K⟩ Y ∅ U.card
    ⟨R.output,I.calls+R.calls⟩

theorem constructTranslated_spec (oracle : MatchingOracleFamily k) (hok : MatchingOracleFamilyCorrect oracle)
    (G : EdgeListGraph k n) (Y : Finset (Fin k)) (hY : Feasible G.toGraph Y)
    (r : ℕ) (hr : ∀ X, Feasible G.toGraph X → (X ∆ Y).card ≤ r) :
    let R := constructTranslated oracle G Y
    Equivalent G.toGraph R.output.2.toGraph ∧ k+R.output.1 ≤ vertexBound k ∧
      R.calls ≤ initializationBudget k (n+k) + (n+k+1)*roundBudget (k+n+k) (stateBudget k r) := by
  let K := flipEdgeListSet G Y
  let I := findInitialState oracle K
  have hs := findInitialState_spec oracle hok K
  have hnorm := flipEdgeListSet_normalized G Y hY
  have hi := findInitialState_calls_le oracle K
  have hn : n+Y.sort.length ≤ n+k := by
    have hc : Y.card ≤ k := by simpa using Finset.card_le_univ Y
    simpa using Nat.add_le_add_left hc n
  cases hI : I.state with
  | none =>
    have hI' : (findInitialState oracle K).state = none := hI
    rw [hI'] at hs
    exact False.elim (hs ∅ hnorm)
  | some U =>
    have hI' : (findInitialState oracle K).state = some U := hI
    rw [hI'] at hs
    have hcap : StateCap K ∅ U.card := by
      intro Z hZ
      exact hs.2 Z (by
        rw [show (Z ∆ (∅ : Finset (Fin k))) = Z from by simp] at hZ
        exact hZ)
    obtain ⟨he,hsize,hc⟩ := finishConstruction_spec oracle hok G ⟨_,K⟩ Y ∅ U.card
      hY (feasible_flipEdgeListSet G Y) hcap
    have hU : U.card ≤ r := by
      have hh := hr (U ∆ Y) ((feasible_flipEdgeListSet G Y U).mp hs.1)
      simpa only [symmDiff_symmDiff_cancel_right] using hh
    have hL : stateBudget k U.card ≤ stateBudget k r := by
      unfold stateBudget
      exact choosePrefix_mono k (min_le_min_left k (Nat.add_le_add_right hU 2))
    have hb : roundBudget (k+(n+Y.sort.length)) (stateBudget k U.card) ≤
        roundBudget (k+n+k) (stateBudget k r) :=
      (roundBudget_mono (by omega : k+(n+Y.sort.length) ≤ k+n+k)).trans
        (roundBudget_mono_budget (k+n+k) hL)
    have hi' : I.calls ≤ initializationBudget k (n+k) := by
      apply hi.trans
      unfold initializationBudget
      gcongr <;> omega
    have hc' := hc.trans (Nat.mul_le_mul (Nat.add_le_add_right hn 1) hb)
    have hI'' : (findInitialState oracle (flipEdgeListSet G Y)).state = some U := hI
    delta constructTranslated
    dsimp only
    rw [hI'']
    exact ⟨he,hsize,Nat.add_le_add hi' hc'⟩

end MMN
