/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Normalization
import MMN.Extremal

/-!
# Bypass and pair cloning

The bypass adds cross edges between external neighbors of a pair. The two endpoints are
omitted from the active set in a bypass repair. Pair cloning provides a matching witness
for such a repair.
-/

namespace MMN

variable {V : Type*}

/-- The vertices other than the two endpoints of an internal pair. -/
def away (u v : V) : Set V := {x | x ≠ u ∧ x ≠ v}

/-- The candidate new bypass edges join distinct outside neighbors of opposite endpoints. -/
def CrossAdj (G : SimpleGraph V) (u v x y : V) : Prop :=
  x ∈ away u v ∧ y ∈ away u v ∧ x ≠ y ∧
    ((G.Adj x u ∧ G.Adj v y) ∨ (G.Adj x v ∧ G.Adj u y))

/-- Add the cross edges to the ambient graph. The endpoints are omitted separately from the active set. -/
def bypass (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ CrossAdj G u v x y
  symm := by
    constructor
    intro x y h
    rcases h with h | ⟨hx, hy, hxy, h⟩
    · exact Or.inl h.symm
    · refine Or.inr ⟨hy, hx, hxy.symm, ?_⟩
      rcases h with ⟨hxu, hvy⟩ | ⟨hxv, huy⟩
      · exact Or.inr ⟨hvy.symm, hxu.symm⟩
      · exact Or.inl ⟨huy.symm, hxv.symm⟩
  loopless.irrefl x := by
    rintro (h | ⟨_, _, h, _⟩)
    · exact G.irrefl h
    · exact h rfl

theorem bypass_adj (G : SimpleGraph V) (u v x y : V) :
    (bypass G u v).Adj x y ↔ G.Adj x y ∨ CrossAdj G u v x y := Iff.rfl

/-- Project a matching by deleting a paired edge or joining the two external mates. -/
theorem matchingOn_bypass {G : SimpleGraph V} {S : Set V} {u v : V}
    (huv : u ≠ v) (hu : u ∈ S) (hv : v ∈ S) (hS : MatchingOn G S) :
    MatchingOn (bypass G u v) (S ∩ away u v) := by
  classical
  obtain ⟨f, hinv, hAdj⟩ := hS
  let p (x : V) := if f x = u then f v else if f x = v then f u else f x
  have hStep : ∀ x ∈ S ∩ away u v,
      p (p x) = x ∧ (bypass G u v).Adj x (p x) ∧ p x ∈ S ∩ away u v := by
    intro x hx
    obtain ⟨hxS, hxu, hxv⟩ := hx
    by_cases hU : f x = u
    · have hfu : f u = x := hU ▸ hinv x
      have hfvU : f v ≠ u := fun h => hxv (by simpa [h, hfu] using hinv v)
      have hfvV : f v ≠ v := (hAdj v hv).1.ne.symm
      have hxfv : x ≠ f v := by
        intro h
        exact huv (hU.symm.trans ((congrArg f h).trans (hinv v)))
      have hfp : p x = f v := if_pos hU
      refine ⟨?_, ?_, ?_⟩
      · calc
          p (p x) = p (f v) := congrArg p hfp
          _ = x := by
            change (if f (f v) = u then f v else if f (f v) = v then f u else f (f v)) = x
            rw [hinv v, if_neg huv.symm, if_pos rfl, hfu]
      · rw [hfp]
        exact Or.inr ⟨⟨hxu, hxv⟩, ⟨hfvU, hfvV⟩, hxfv,
          Or.inl ⟨hU ▸ (hAdj x hxS).1, (hAdj v hv).1⟩⟩
      · rw [hfp]
        exact ⟨(hAdj v hv).2, hfvU, hfvV⟩
    · by_cases hV : f x = v
      · have hfv : f v = x := hV ▸ hinv x
        have hfuU : f u ≠ u := (hAdj u hu).1.ne.symm
        have hfuV : f u ≠ v := fun h => hxu (by simpa [h, hfv] using hinv u)
        have hxfu : x ≠ f u := by
          intro h
          exact huv.symm (hV.symm.trans ((congrArg f h).trans (hinv u)))
        have hfp : p x = f u := by
          change (if f x = u then f v else if f x = v then f u else f x) = f u
          rw [if_neg hU, if_pos hV]
        refine ⟨?_, ?_, ?_⟩
        · calc
            p (p x) = p (f u) := congrArg p hfp
            _ = x := by
              change (if f (f u) = u then f v else if f (f u) = v then f u else f (f u)) = x
              rw [hinv u, if_pos rfl, hfv]
        · rw [hfp]
          exact Or.inr ⟨⟨hxu, hxv⟩, ⟨hfuU, hfuV⟩, hxfu,
            Or.inr ⟨hV ▸ (hAdj x hxS).1, (hAdj u hu).1⟩⟩
        · rw [hfp]
          exact ⟨(hAdj u hu).2, hfuU, hfuV⟩
      · have hfp : p x = f x := by simp [p, hU, hV]
        refine ⟨?_, ?_, ?_⟩
        · simp [hfp, p, hinv x, hxu, hxv]
        · rw [hfp]
          exact Or.inl (hAdj x hxS).1
        · rw [hfp]
          exact ⟨(hAdj x hxS).2, hU, hV⟩
  exact matchingOn_of_localInvolution p (fun x hx => (hStep x hx).1)
    (fun x hx => (hStep x hx).2)

/-- A matching off the pair can be extended by matching its endpoints to each other. -/
theorem matchingOn_insert_pair {G : SimpleGraph V} {S : Set V} {u v : V}
    (huv : G.Adj u v) (hu : u ∈ S) (hv : v ∈ S)
    (hS : MatchingOn G (S ∩ away u v)) : MatchingOn G S := by
  classical
  obtain ⟨f, hinv, hAdj⟩ := hS
  let p (x : V) := if x = u then v else if x = v then u else f x
  apply matchingOn_of_localInvolution p
  · intro x hx
    by_cases hU : x = u
    · subst x
      simp [p, huv.ne.symm]
    · by_cases hV : x = v
      · subst x
        simp [p, huv.ne.symm]
      · have h := (hAdj x ⟨hx, hU, hV⟩).2.2
        simp [p, hU, hV, h.1, h.2, hinv x]
  · intro x hx
    by_cases hU : x = u
    · subst x
      simpa [p] using And.intro huv hv
    · by_cases hV : x = v
      · subst x
        simpa [p, huv.ne.symm] using And.intro huv.symm hu
      · simpa [p, hU, hV] using And.intro (hAdj x ⟨hx, hU, hV⟩).1
          (hAdj x ⟨hx, hU, hV⟩).2.1


/-- A vertex embedding containing the retained set preserves its matching states. -/
theorem matchingOn_comap_embedding {W : Type*} (e : V ↪ W) (G : SimpleGraph W)
    (S : Set W) (hS : S ⊆ Set.range e) :
    MatchingOn (G.comap e) (e ⁻¹' S) ↔ MatchingOn G S := by
  classical
  let back (w : W) (h : w ∈ S) : V := Classical.choose (hS h)
  have hback (w : W) (h : w ∈ S) : e (back w h) = w := Classical.choose_spec (hS h)
  constructor
  · rintro ⟨f, hinv, hAdj⟩
    let p (w : W) := if h : w ∈ S then e (f (back w h)) else w
    have hp (w : W) (h : w ∈ S) : p w = e (f (back w h)) := dif_pos h
    have hAdj' (w : W) (h : w ∈ S) : G.Adj w (p w) ∧ p w ∈ S := by
      have hx : back w h ∈ e ⁻¹' S := by simpa [Set.mem_preimage, hback] using h
      obtain ⟨hh, hs⟩ := hAdj _ hx
      change G.Adj (e (back w h)) (e (f (back w h))) at hh
      rw [hp w h]
      exact ⟨(congrArg (fun a : W => G.Adj a (e (f (back w h)))) (hback w h)).mp hh, hs⟩
    apply matchingOn_of_localInvolution p _ hAdj'
    intro w h
    have h' := (hAdj' w h).2
    have hb : back (p w) h' = f (back w h) :=
      e.injective ((hback _ h').trans (hp _ h))
    calc
      p (p w) = e (f (back (p w) h')) := hp _ h'
      _ = e (f (f (back w h))) := congrArg (fun a => e (f a)) hb
      _ = e (back w h) := congrArg (fun a => e a) (hinv _)
      _ = w := hback w h
  · rintro ⟨f, hinv, hAdj⟩
    let p (x : V) := if h : e x ∈ S then back (f (e x)) (hAdj _ h).2 else x
    have hp (x : V) (h : e x ∈ S) : e (p x) = f (e x) := by
      calc
        e (p x) = e (back (f (e x)) (hAdj _ h).2) :=
          congrArg (fun a => e a) (show p x = back (f (e x)) (hAdj _ h).2 from dif_pos h)
        _ = f (e x) := hback _ (hAdj _ h).2
    have hAdj' (x : V) (h : x ∈ e ⁻¹' S) : (G.comap e).Adj x (p x) ∧
        p x ∈ e ⁻¹' S := by
      change e x ∈ S at h
      change G.Adj (e x) (e (p x)) ∧ e (p x) ∈ S
      rw [hp _ h]
      exact hAdj _ h
    apply matchingOn_of_localInvolution p _ hAdj'
    intro x h
    apply e.injective
    rw [hp _ (hAdj' x h).2, hp _ h, hinv]

/-- Replacing a matched edge by its two attachments to the fresh clone pair. -/
def clonePair (G : SimpleGraph V) (u v : V) : SimpleGraph (V ⊕ Bool) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr b => a ∈ away u v ∧ G.Adj a (if b then v else u)
    | .inr a, .inl b => b ∈ away u v ∧ G.Adj b (if a then v else u)
    | .inr a, .inr b => a ≠ b
  symm := by
    constructor
    rintro (_ | _) (_ | _) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  loopless.irrefl := by
    rintro (_ | _) h
    · exact G.irrefl h
    · exact h rfl

/-- The two clone vertices are always retained. -/
def cloneState (S : Set V) : Set (V ⊕ Bool) :=
  {x | x.elim (fun v => v ∈ S) (fun _ => True)}

/-- A new matching with a missing cross edge induces one with a fresh clone pair. -/
theorem matchingOn_clone_of_added_edge {G : SimpleGraph V} {S : Set V}
    {u v a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (haa : a ∈ away u v) (hbb : b ∈ away u v)
    (hab : a ≠ b) (hau : G.Adj a u) (hbv : G.Adj b v)
    (hbad : ¬ MatchingOn G S) (hgood : MatchingOn (G ⊔ SimpleGraph.edge a b) S) :
    MatchingOn (clonePair G u v) (cloneState S) := by
  classical
  obtain ⟨f, hinv, hAdj⟩ := hgood
  have hfa : f a = b := by
    by_contra hfa
    apply hbad
    refine ⟨f, hinv, fun x hx => ⟨?_, (hAdj x hx).2⟩⟩
    apply ((SimpleGraph.sup_adj ..).mp (hAdj x hx).1).resolve_right
    intro he
    rcases ((SimpleGraph.edge_adj ..).mp he).1 with ⟨hx, h⟩ | ⟨hx, h⟩
    · have hfa' : f a = b := (congrArg f hx).symm.trans h
      exact hfa hfa'
    · have hfb' : f b = a := (congrArg f hx).symm.trans h
      exact hfa ((congrArg f hfb').symm.trans (hinv b))
  have hfb : f b = a := hfa ▸ hinv a
  let p : V ⊕ Bool → V ⊕ Bool
    | .inl x => if x = a then .inr false else if x = b then .inr true else .inl (f x)
    | .inr r => .inl (if r then b else a)
  have hOther (x : V) (hx : x ≠ a) (hy : x ≠ b) :
      f x ≠ a ∧ f x ≠ b := by
    refine ⟨fun h => hy ?_, fun h => hx ?_⟩
    · exact ((congrArg f h).symm.trans (hinv x)).symm.trans hfa
    · exact ((congrArg f h).symm.trans (hinv x)).symm.trans hfb
  apply matchingOn_of_localInvolution p
  · intro z hz
    rcases z with x | r
    · by_cases hx : x = a
      · subst x
        simp [p]
      · by_cases hy : x = b
        · subst x
          simp [p, hx]
        · obtain ⟨ha', hb'⟩ := hOther x hx hy
          simp [p, hx, hy, ha', hb', hinv x]
    · cases r <;> simp [p, hab.symm]
  · intro z hz
    rcases z with x | r
    · change x ∈ S at hz
      by_cases hx : x = a
      · subst x
        simp [p, clonePair, cloneState, haa, hau]
      · by_cases hy : x = b
        · subst x
          simp [p, hx, clonePair, cloneState, hbb, hbv]
        · have hadj : G.Adj x (f x) := ((SimpleGraph.sup_adj ..).mp (hAdj x hz).1).resolve_right
            (fun h => (((SimpleGraph.edge_adj ..).mp h).1).elim (fun h => hx h.1) (fun h => hy h.1))
          simpa [p, hx, hy, clonePair, cloneState] using And.intro hadj (hAdj x hz).2
    · cases r
      · simp [p, clonePair, cloneState, haa, hau, ha]
      · simp [p, clonePair, cloneState, hbb, hbv, hb]

/-- Project a two-copy matching through both pairs to the bypass on the original vertices. -/
theorem matchingOn_clone_to_bypass {G : SimpleGraph V} {S : Set V} {u v : V}
    (huv : u ≠ v) (hu : u ∈ S) (hv : v ∈ S)
    (h : MatchingOn (clonePair G u v) (cloneState S)) :
    MatchingOn (bypass G u v) (S ∩ away u v) := by
  let e : V ↪ (V ⊕ Bool) := ⟨Sum.inl, Sum.inl_injective⟩
  let C := clonePair G u v
  let Q : Set (V ⊕ Bool) := cloneState S ∩ away (.inr false) (.inr true)
  have hQ : Q ⊆ Set.range e := by
    rintro (x | c) h
    · exact ⟨x, rfl⟩
    · cases c
      · exact False.elim (h.2.1 rfl)
      · exact False.elim (h.2.2 rfl)
  have hdel : MatchingOn (bypass C (.inr false) (.inr true)) Q :=
    matchingOn_bypass (by intro he; cases he) trivial trivial h
  have hmatch := (matchingOn_comap_embedding e _ Q hQ).mpr hdel
  have hpre : e ⁻¹' Q = S := by
    ext x
    simp [e, Q, cloneState, away]
  have heq : (bypass C (.inr false) (.inr true)).comap e = bypass G u v := by
    ext a b
    change G.Adj a b ∨ (_ ∧ _ ∧ _ ∧
        (((a ∈ away u v ∧ G.Adj a u) ∧ (b ∈ away u v ∧ G.Adj b v)) ∨
        ((a ∈ away u v ∧ G.Adj a v) ∧ (b ∈ away u v ∧ G.Adj b u)))) ↔ _
    simp [bypass_adj, CrossAdj, away]
    tauto
  rw [hpre, heq] at hmatch
  have hresult := matchingOn_bypass huv hu hv hmatch
  have hidem : bypass (bypass G u v) u v = bypass G u v := by
    ext a b
    simp only [bypass_adj, CrossAdj, away, Set.mem_setOf_eq, ne_eq, not_true_eq_false, and_false,
      false_and, and_self, or_false, or_assoc]
    tauto
  simpa only [hidem] using hresult

end MMN
