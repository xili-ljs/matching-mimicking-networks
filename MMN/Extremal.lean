/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Basic

/-!
# Extremal representatives

Choose a graph of minimum internal order in its equivalence class, then maximize the
edge count at that order.
-/

namespace MMN

/-- A minimum-order representative that has no equivalent strict supergraph. -/
def IsExtremal {k n : ℕ} (G : SimpleGraph (Vertex k n)) : Prop :=
  (∀ {m : ℕ} (H : SimpleGraph (Vertex k m)), Equivalent G H → n ≤ m) ∧
  (∀ (H : SimpleGraph (Vertex k n)), G < H → ¬ Equivalent G H)

/-- First minimize internal order, then maximize edge count at that order. -/
theorem exists_extremal {k n : ℕ} (G : SimpleGraph (Vertex k n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Vertex k m)), Equivalent G H ∧ IsExtremal H := by
  classical
  let p (m : ℕ) := ∃ H : SimpleGraph (Vertex k m), Equivalent G H
  have hp : ∃ m, p m := ⟨n, G, fun _ => Iff.rfl⟩
  let m := Nat.find hp
  obtain ⟨H₀, h₀⟩ := Nat.find_spec hp
  let q (z : ℕ) :=
    ∃ H : SimpleGraph (Vertex k m), Equivalent G H ∧ H.edgeSet.ncard = z
  let bound := Nat.card (Sym2 (Vertex k m))
  have hbound (H : SimpleGraph (Vertex k m)) : H.edgeSet.ncard ≤ bound :=
    Set.ncard_le_card H.edgeSet
  obtain ⟨H, hH, hcard⟩ := Nat.findGreatest_spec (P := q) (hbound H₀) ⟨H₀, h₀, rfl⟩
  refine ⟨m, H, hH, ?_, ?_⟩
  · intro j J hJ
    exact Nat.find_min' hp (show p j from ⟨J, fun X => (hH X).trans (hJ X)⟩)
  · intro J hlt hJ
    have heq : Equivalent G J := fun X => (hH X).trans (hJ X)
    have hle := Nat.le_findGreatest (P := q) (hbound J) ⟨J, heq, rfl⟩
    have hlt' := Set.ncard_lt_ncard (SimpleGraph.edgeSet_strict_mono hlt)
    exact (not_lt_of_ge (hcard ▸ hle)) hlt'

/-- Feasibility is monotone under adding edges while keeping terminal labels. -/
theorem feasible_mono {k n : ℕ} {G H : SimpleGraph (Vertex k n)}
    (h : G ≤ H) {X : Finset (Fin k)} (hX : Feasible G X) : Feasible H X := by
  obtain ⟨M, hM⟩ := hX
  have hsub : M.spanningCoe ≤ H.induce (retained X) := by
    intro u v huv
    exact h (M.adj_sub huv)
  exact ⟨_, (SimpleGraph.Subgraph.IsPerfectMatching.toSubgraph_iff hsub).mpr hM⟩

/-- Every strict supergraph of an extremal representative admits a new state. -/
theorem supergraph_repair {k n : ℕ} {G H : SimpleGraph (Vertex k n)}
    (hG : IsExtremal G) (h : G < H) :
    ∃ X, ¬ Feasible G X ∧ Feasible H X := by
  classical
  by_contra hn
  push Not at hn
  exact hG.2 H h (fun X => ⟨feasible_mono h.le, fun hX => by
    by_contra hnot
    exact hn X hnot hX⟩)

/-- A missing edge yields a new feasible state, witnessed by a matching using the edge. -/
theorem edge_addition_repair {k n : ℕ} {G : SimpleGraph (Vertex k n)}
    (hG : IsExtremal G) {a b : Vertex k n} (hab : a ≠ b) (hn : ¬ G.Adj a b) :
    ∃ (X : Finset (Fin k)) (ha : a ∈ retained (n := n) X) (hb : b ∈ retained (n := n) X)
      (M : ((G ⊔ SimpleGraph.edge a b).induce (retained X)).Subgraph),
      ¬ Feasible G X ∧ M.IsPerfectMatching ∧ M.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  classical
  obtain ⟨X, hX, M, hM⟩ := supergraph_repair hG (SimpleGraph.lt_sup_edge G a b hab hn)
  have hnot : ¬ M.spanningCoe ≤ G.induce (retained X) := by
    intro h
    exact hX ⟨_, (SimpleGraph.Subgraph.IsPerfectMatching.toSubgraph_iff h).mpr hM⟩
  change ¬ (∀ u v : retained (n := n) X, M.Adj u v → G.Adj u.val v.val) at hnot
  push Not at hnot
  obtain ⟨u, v, huv, hGuv⟩ := hnot
  have hm : M.Adj u v := huv
  have hAdj : (G ⊔ SimpleGraph.edge a b).Adj u.val v.val := M.adj_sub hm
  change ¬ G.Adj u.val v.val at hGuv
  have hed := (SimpleGraph.sup_adj ..).mp hAdj |>.resolve_left hGuv
  rcases ((SimpleGraph.edge_adj ..).mp hed).1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · subst a
    subst b
    exact ⟨X, u.property, v.property, M, hX, hM, hm⟩
  · subst a
    subst b
    exact ⟨X, v.property, u.property, M, hX, hM, hm.symm⟩


end MMN
