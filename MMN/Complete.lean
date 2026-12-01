/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.ActualCollapse
import MMN.ActualBarrierBudget
import MMN.CompressionBridge
import MMN.BackgroundPartition
import MMN.PaddedSelection
import MMN.CompressionRelabel
import MMN.RepairCountBridge
import MMN.RetainedQuotient
import MMN.ActualBoundary

/-!
# Quartic existence theorem

Assemble regular-block compression, the single-state repair bound, and the counting
theorem for normalized graphs.
-/

namespace MMN
open scoped Classical

/-- The regular-compression assertion with a specified decision instance for vertex
    equality. -/
private def compressionAt (k n p : ℕ) (G : SimpleGraph (Vertex k n))
    (e : Fin p × Bool ≃ Fin n) (X : Finset (Fin k))
    (d : DecidableEq (Vertex k n)) : Prop :=
  letI : DecidableEq (Vertex k n) := d
  ∀ C : OddBarrier G (retained X),
    regularLargeCount C (retained ∅) (fixedPairMate e) ≤ (5*k).choose 2

/-- Membership of the retained empty state means being an internal vertex. -/
private theorem internal_eq_inr {k n : ℕ} {x : Vertex k n}
    (hx : x ∈ retained (∅ : Finset (Fin k))) :
    ∃ j : Fin n, x = .inr j := by
  cases x with
  | inl t => simp [retained] at hx
  | inr j => exact ⟨j,rfl⟩

set_option maxHeartbeats 1000000 in
/-- Prove regular compression with a fixed linear order on vertices, then transport the
    count to the requested equality instance. -/
private theorem regular_compression_with_order (k n p : ℕ)
    (G : SimpleGraph (Vertex k n)) (e : Fin p × Bool ≃ Fin n)
    (hext : IsExtremal G)
    (hedge : ∀ j, G.Adj (.inr (e (j,false))) (.inr (e (j,true))))
    (X : Finset (Fin k)) (o : LinearOrder (Vertex k n)) :
    compressionAt k n p G e X (@LinearOrder.toDecidableEq (Vertex k n) o) := by
  classical
  letI : LinearOrder (Vertex k n) := o
  letI : DecidableEq (Vertex k n) := @LinearOrder.toDecidableEq (Vertex k n) o
  unfold compressionAt
  intro C
  let I : Set (Vertex k n) := retained ∅
  let f : Vertex k n → Vertex k n := fixedPairMate (k := k) e
  have hf : Function.Involutive f := fixedPairMate_involutive (k := k) e
  have hm : ∀ x ∈ I, G.Adj x (f x) ∧ f x ∈ I := fixedPairMate_matching G e hedge
  have hI : I ⊆ retained X := by
    intro x hx
    cases x with
    | inl t => simp [I, retained] at hx
    | inr i => trivial
  let T : Finset (Vertex k n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hT (x : Vertex k n) : x ∈ T ↔ x ∉ I := by
    cases x with
    | inl t =>
      constructor
      · intro _
        simp [I, retained]
      · intro _
        exact Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩
    | inr i =>
      constructor
      · intro h
        obtain ⟨t, _, ht⟩ := Finset.mem_map.mp h
        cases ht
      · intro h
        exact False.elim (h trivial)
  have hTk : T.card ≤ k := by simp [T]
  obtain ⟨L⟩ := exists_regular_layout (I := I) C T k hT hTk hI f hf hm
  obtain ⟨B,hB,a,ha,hY⟩ := L.actual_selection hI hf hm
  have hforward (Y : Finset (Fin k)) (hM : MatchingOn G (retained Y)) :
      MatchingOn (L.support B a) (retained Y) := by
    have hsub : I ⊆ retained Y := by
      intro x hx
      cases x with
      | inl t => simp [I, retained] at hx
      | inr i => trivial
    exact hY (retained Y) hsub hM
  let cv : Vertex k n → Vertex k n := L.collapseV B
  have ht (t : Fin k) : cv (.inl t) = .inl t := by
    rcases L.collapseV_eq_or_internal B (.inl t) with h | h
    · exact h
    · have hn : (Sum.inl t : Vertex k n) ∉ I := by simp [I, retained]
      exact False.elim (hn h.1)
  have hi (i : Fin n) : ∃ j : Fin n, cv (.inr i) = .inr j := by
    rcases L.collapseV_eq_or_internal B (.inr i) with h | h
    · exact ⟨i,h⟩
    · exact internal_eq_inr h.2
  have hcv : ∀ x : Vertex k n, cv x = x :=
    extremal_collapse_identity G (L.support B a) hext cv
      (L.collapseV_idem B) ht hi
      (L.collapseV_closed hI B a) (L.collapseV_edge hI hf B a ha) hforward
  have hfix := L.collapse_coords_fixed B hcv
  have hlarge : regularLargeCount C I f ≤ B.card :=
    L.regular_large_le_selected B hfix
  have hchoose : L.W.card.choose 2 ≤ (5*k).choose 2 := Nat.choose_le_choose 2 L.Wcard
  exact hlarge.trans (hB.trans hchoose)

/-- Equip the finite vertex type with a linear order and apply the ordered compression bound. -/
theorem regular_compression_bound : RegularCompressionBound := by
  intro k n p G e hk hext hedge X
  let d : DecidableEq (Vertex k n) := inferInstance
  let ord : LinearOrder (Vertex k n) := LinearOrder.lift'
    (Fintype.equivFin (Vertex k n)) (Fintype.equivFin (Vertex k n)).injective
  have hd : @LinearOrder.toDecidableEq (Vertex k n) ord = d := by
    funext x y
    exact Subsingleton.elim _ _
  have h := regular_compression_with_order k n p G e hext hedge X ord
  have ht : compressionAt k n p G e X d :=
    Eq.mp (congrArg (compressionAt k n p G e X) hd) h
  exact ht

theorem bypass_repair_bound : BypassRepairBound :=
  bypass_repair_bound_of_regular_compression regular_compression_bound

theorem mmn : MMNStatement := mmn_of_bypass_bound bypass_repair_bound

end MMN
