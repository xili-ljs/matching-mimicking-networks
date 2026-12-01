/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.ExchangeRoutes
import MMN.LowerBound

/-!
# Grid exchange demands

Combine exchange cuts and disjoint routes to obtain a distinct vertex for every grid
cell.
-/

namespace MMN

open Relation

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem exchange_pair_set (B : Finset V) (a b x y : V) :
    (B \ {a, b}) ∪ {x, y} = insert x (insert y ((B.erase a).erase b)) := by
  ext v
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_erase]
  tauto

/-- The pair of source and sink labels associated with a grid cell. -/
def cellPair {m : ℕ} (s : Fin m → Bool → V) (i : Fin m) : Finset V :=
  {s i false, s i true}

/-- All cells of a rectangle can be realized simultaneously by a slot
 assignment, using distinct labels for its routes. -/
def RectangleDemand {m : ℕ} (R : V → V → Prop) (B : Finset V)
    (s t : Fin m → Bool → V) (I J : Finset (Fin m)) : Prop :=
  ∃ Y X : Finset V, Y ⊆ B ∧ Disjoint X B ∧ Y.card = I.card * J.card ∧
    (∀ y ∈ Y, ∃ i ∈ I, y ∈ cellPair s i) ∧
    (∀ x ∈ X, ∃ j ∈ J, x ∈ cellPair t j) ∧
    SlotAssignment R B ((B \ Y) ∪ X)

/-- A rectangle assignment contains one disjoint route per cell if a
 double exchange within a single cell is forbidden. -/
theorem rectangle_assignment_routes {m : ℕ} (R : V → V → Prop) (B : Finset V)
    (s t : Fin m → Bool → V) (I J : Finset (Fin m))
    (hdiag : ∀ b ∈ B, R b b)
    (hbad : ∀ i j a b x y, a ∈ cellPair s i → b ∈ cellPair s i → a ≠ b →
      x ∈ cellPair t j → y ∈ cellPair t j → x ≠ y →
      ¬ SlotAssignment R B (insert x (insert y ((B.erase a).erase b))))
    (hd : RectangleDemand R B s t I J) :
    ∃ (Y : Finset V) (f : B → V) (a : I × J → Y) (z : Y → V),
      Function.Injective a ∧ (∀ b, R b.val (f b)) ∧
      (∀ c : I × J, (a c).val ∈ cellPair s c.1.val ∧
        z (a c) ∈ cellPair t c.2.val ∧
        ReflTransGen (assignmentStep f) (a c).val (z (a c))) ∧
      (∀ u v : Y, u ≠ v → Disjoint
        {w | ReflTransGen (assignmentStep f) u.val w}
        {w | ReflTransGen (assignmentStep f) v.val w}) := by
  classical
  obtain ⟨Y, X, hY, hXB, hcard, hs, ht, f, hf, hfa⟩ := hd
  let T := (B \ Y) ∪ X
  have hT (b : B) : f b ∈ T := (hfa b).1
  have hnot (u : Y) : u.val ∉ T := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_sdiff.mp h).2 u.prop
    · exact Finset.disjoint_left.mp hXB h (hY u.prop)
  have hroute (u : Y) := assignment_reach_sink f hf hT (hY u.prop) (hnot u)
  let z (u : Y) : V := Classical.choose (hroute u).exists
  have hz (u : Y) : z u ∉ B ∧ z u ∈ T ∧ ReflTransGen (assignmentStep f) u.val (z u) :=
    Classical.choose_spec (hroute u).exists
  have hzX (u : Y) : z u ∈ X := by
    rcases Finset.mem_union.mp (hz u).2.1 with h | h
    · exact False.elim ((hz u).1 (Finset.mem_sdiff.mp h).1)
    · exact h
  have hdis (u v : Y) (huv : u ≠ v) := assignment_reach_disjoint f hf hT
    (hnot u) (hnot v) (fun h => huv (Subtype.ext h))
  have hzinj : Function.Injective z := by
    intro u v h
    by_contra hne
    exact Set.disjoint_left.mp (hdis u v hne) (hz u).2.2 (h.symm ▸ (hz v).2.2)
  have hrow (u : Y) : ∃ i : I, u.val ∈ cellPair s i.val := by
    obtain ⟨i, hi, hu⟩ := hs u.val u.prop
    exact ⟨⟨i, hi⟩, hu⟩
  have hcol (u : Y) : ∃ j : J, z u ∈ cellPair t j.val := by
    obtain ⟨j, hj, hu⟩ := ht (z u) (hzX u)
    exact ⟨⟨j, hj⟩, hu⟩
  let cell (u : Y) : I × J := ⟨Classical.choose (hrow u), Classical.choose (hcol u)⟩
  have hcell (u : Y) : u.val ∈ cellPair s (cell u).1.val ∧
      z u ∈ cellPair t (cell u).2.val :=
    ⟨Classical.choose_spec (hrow u), Classical.choose_spec (hcol u)⟩
  have hinj : Function.Injective cell := by
    intro u v he
    by_contra hne
    have huv : u.val ≠ v.val := fun h => hne (Subtype.ext h)
    have hzz : z u ≠ z v := fun h => hne (hzinj h)
    have hsub : ({u.val, v.val} : Finset V) ⊆ B := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hY u.prop
      · rw [Finset.mem_singleton.mp hw]
        exact hY v.prop
    have hAT : Disjoint ({u.val, v.val} : Finset V) T := by
      apply Finset.disjoint_left.mpr
      intro w hw ht'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hnot u ht'
      · exact hnot v (Finset.mem_singleton.mp hw ▸ ht')
    have hX' : ∀ a ∈ ({u.val, v.val} : Finset V), ∀ x, x ∉ B →
        ReflTransGen (assignmentStep f) a x → x ∈ ({z u, z v} : Finset V) := by
      intro a ha x hxB hp
      rcases Finset.mem_insert.mp ha with rfl | ha
      · have hxT := (reach_eq_or_mem f hT hp).resolve_left (fun h => hxB (h.symm ▸ hY u.prop))
        have he' := (hroute u).unique ⟨hxB, hxT, hp⟩ (hz u)
        exact Finset.mem_insert.mpr (Or.inl he')
      · have ha' := Finset.mem_singleton.mp ha
        subst a
        have hxT := (reach_eq_or_mem f hT hp).resolve_left (fun h => hxB (h.symm ▸ hY v.prop))
        have he' := (hroute v).unique ⟨hxB, hxT, hp⟩ (hz v)
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he'))
    have hswap := slotAssignment_restrict_routes R B T {u.val, v.val} {z u, z v}
      hdiag f hf hT (fun b => (hfa b).2) hsub hAT hX'
    rw [exchange_pair_set] at hswap
    exact hbad (cell u).1.val (cell u).2.val u.val v.val (z u) (z v)
      (hcell u).1 (he.symm ▸ (hcell v).1) huv (hcell u).2 (he.symm ▸ (hcell v).2) hzz hswap
  have hsize : Fintype.card Y = Fintype.card (I × J) := by
    simpa using hcard
  have hsurj : Function.Surjective cell := by
    by_contra hn
    have hh := Fintype.card_lt_of_injective_not_surjective cell hinj hn
    omega
  let e := Equiv.ofBijective cell ⟨hinj, hsurj⟩
  refine ⟨Y, f, e.symm, z, e.symm.injective, fun b => (hfa b).2, ?_, hdis⟩
  intro c
  have he : cell (e.symm c) = c := e.apply_symm_apply c
  have h1 : (cell (e.symm c)).1 = c.1 := congrArg Prod.fst he
  have h2 : (cell (e.symm c)).2 = c.2 := congrArg Prod.snd he
  exact ⟨by simpa only [h1] using (hcell (e.symm c)).1,
    by simpa only [h2] using (hcell (e.symm c)).2,
    (hz (e.symm c)).2.2⟩

/-- The grid demand forces a distinct original vertex for every cell. -/
theorem grid_exchange_card_le {m : ℕ} (R : V → V → Prop) (B : Finset V)
    (s t : Fin m → Bool → V) (hdiag : ∀ b ∈ B, R b b)
    (hsB : ∀ i b, s i b ∈ B) (htB : ∀ j b, t j b ∉ B)
    (hsne : ∀ i, s i false ≠ s i true) (htne : ∀ j, t j false ≠ t j true)
    (hsingle : ∀ i j a x, a ∈ cellPair s i → x ∈ cellPair t j →
      SlotAssignment R B (insert x (B.erase a)))
    (hbad : ∀ i j a b x y, a ∈ cellPair s i → b ∈ cellPair s i → a ≠ b →
      x ∈ cellPair t j → y ∈ cellPair t j → x ≠ y →
      ¬ SlotAssignment R B (insert x (insert y ((B.erase a).erase b))))
    (hrect : ∀ i i' j j', RectangleDemand R B s t {i, i'} {j, j'}) :
    m*m ≤ Fintype.card V := by
  classical
  have hcert (p : Fin m × Fin m) : ∃ C : Finset V, ∃ c : V,
      B ∩ slotNeighbors R C = insert c C ∧
      (∀ a ∈ cellPair s p.1, a ∈ slotNeighbors R C) ∧
      (∀ x ∈ cellPair t p.2, x ∉ slotNeighbors R C) := by
    have hsf : s p.1 false ∈ cellPair s p.1 := by simp [cellPair]
    have hst : s p.1 true ∈ cellPair s p.1 := by simp [cellPair]
    have htf : t p.2 false ∈ cellPair t p.2 := by simp [cellPair]
    have htt : t p.2 true ∈ cellPair t p.2 := by simp [cellPair]
    obtain ⟨C,c,_,_,_,hc,haf,hat,hxf,hxt⟩ := exists_exchange_cut R B hdiag
      (s p.1 false) (s p.1 true) (t p.2 false) (t p.2 true)
      (hsB _ _) (hsB _ _) (hsne _) (htB _ _) (htB _ _) (htne _)
      (hsingle _ _ _ _ hsf htf) (hsingle _ _ _ _ hsf htt)
      (hsingle _ _ _ _ hst htf) (hsingle _ _ _ _ hst htt)
      (hbad _ _ _ _ _ _ hsf hst (hsne _) htf htt (htne _))
    refine ⟨C,c,hc,?_,?_⟩
    · intro a ha
      simp only [cellPair,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact haf
      · exact hat
    · intro x hx
      simp only [cellPair,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hxf
      · exact hxt
  let C (p : Fin m × Fin m) := Classical.choose (hcert p)
  let cut (p : Fin m × Fin m) := Classical.choose (Classical.choose_spec (hcert p))
  have hc (p : Fin m × Fin m) := Classical.choose_spec (Classical.choose_spec (hcert p))
  apply grid_cuts_card_le cut
  intro p q hpq
  let I : Finset (Fin m) := {p.1,q.1}
  let J : Finset (Fin m) := {p.2,q.2}
  let u : I × J := ⟨⟨p.1,by simp [I]⟩,⟨p.2,by simp [J]⟩⟩
  let v : I × J := ⟨⟨q.1,by simp [I]⟩,⟨q.2,by simp [J]⟩⟩
  have huv : u ≠ v := by
    intro he
    apply hpq
    exact Prod.ext (congrArg (fun c : I × J => c.1.val) he)
      (congrArg (fun c : I × J => c.2.val) he)
  obtain ⟨Y,f,a,z,hinj,hR,hpath,hdis⟩ := rectangle_assignment_routes R B s t I J
    hdiag hbad (hrect p.1 q.1 p.2 q.2)
  refine ⟨{w | ReflTransGen (assignmentStep f) (a u).val w},
    {w | ReflTransGen (assignmentStep f) (a v).val w},
    hdis (a u) (a v) (fun he => huv (hinj he)),?_,?_⟩
  · exact exchange_cut_mem_assignment_reach R B (C p) f hR (cut p) _ _
      (hc p).1 ((hc p).2.1 _ (hpath u).1) ((hc p).2.2 _ (hpath u).2.1) (hpath u).2.2
  · exact exchange_cut_mem_assignment_reach R B (C q) f hR (cut q) _ _
      (hc q).1 ((hc q).2.1 _ (hpath v).1) ((hc q).2.2 _ (hpath v).2.1) (hpath v).2.2

end MMN
