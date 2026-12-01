/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Assembly
import MMN.TutteMatrix

/-!
# Fiber quotients

A quotient edge represents a perfect matching on the union of two fibers.
Disjoint matched quotient edges can therefore be lifted simultaneously.
The final lemma transfers a nonsingular supported skew matrix to a matching
of the original graph.
-/

namespace MMN

variable {V W : Type*}

/-- The fiber of a quotient vertex consists of all original vertices mapped
    to it by `q`. The vertices mapped to `none` form the deleted fiber. -/
def compressionFiber (q : V → Option W) (w : W) : Set V := {x | q x = some w}

def deletedFiber (q : V → Option W) : Set V := {x | q x = none}

def liftedState (q : V → Option W) (X : Set W) : Set V :=
  {x | q x = none ∨ ∃ w ∈ X, q x = some w}

/-- Distinct quotient vertices are adjacent when the union of their two fibers admits a
    perfect matching in `G`. Disjoint quotient edges have disjoint fibers, so their
    matchings can be assembled. -/
def fiberQuotient (G : SimpleGraph V) (q : V → Option W) : SimpleGraph W where
  Adj a b := a ≠ b ∧ MatchingOn G (compressionFiber q a ∪ compressionFiber q b)
  symm := by
    constructor
    intro a b h
    exact ⟨h.1.symm,by simpa only [Set.union_comm] using h.2⟩
  loopless.irrefl a h := h.1 rfl

/-- Lift a quotient matching by taking the union of the local perfect matchings
    on the fibers of its matched pairs and the matching on the deleted fiber.
    These vertex sets partition the lifted state. -/
theorem matchingOn_fiberQuotient_lift [LinearOrder W]
    (G : SimpleGraph V) (q : V → Option W) (X : Set W)
    (hdel : MatchingOn G (deletedFiber q))
    (hX : MatchingOn (fiberQuotient G q) X) : MatchingOn G (liftedState q X) := by
  classical
  obtain ⟨p,hp,hAdj⟩ := hX
  let R := {w : W // w ∈ X ∧ w < p w}
  let B : Option R → Set V := fun j => match j with
    | none => deletedFiber q
    | some i => compressionFiber q i.val ∪ compressionFiber q (p i.val)
  have hsub : ∀ j, B j ⊆ liftedState q X := by
    rintro (_ | i) x hx
    · exact Or.inl hx
    · rcases hx with h | h
      · exact Or.inr ⟨i.val,i.property.1,h⟩
      · exact Or.inr ⟨p i.val,(hAdj i.val i.property.1).2,h⟩
  have hcover : ∀ x ∈ liftedState q X, ∃ j, x ∈ B j := by
    intro x hx
    rcases hx with h | ⟨w,hw,hq⟩
    · exact ⟨none,h⟩
    · by_cases hlt : w < p w
      · exact ⟨some ⟨w,hw,hlt⟩,Or.inl hq⟩
      · have hne : w ≠ p w := (hAdj w hw).1.1
        have hlt' : p w < w := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
        let i : R := ⟨p w,(hAdj w hw).2,by simpa only [hp w] using hlt'⟩
        refine ⟨some i,Or.inr ?_⟩
        change q x = some (p (p w))
        simpa only [hp w] using hq
  have hmin (i : R) {w : W} (hw : w = i.val ∨ w = p i.val) :
      min w (p w) = i.val := by
    rcases hw with rfl | rfl
    · exact min_eq_left i.property.2.le
    · rw [hp]
      exact min_eq_right i.property.2.le
  have hmember (i : R) (x : V) (hx : x ∈ B (some i)) :
      ∃ w : W, q x = some w ∧ min w (p w) = i.val := by
    rcases hx with h | h
    · exact ⟨i.val,h,hmin i (Or.inl rfl)⟩
    · exact ⟨p i.val,h,hmin i (Or.inr rfl)⟩
  have hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases i with _ | i <;> rcases j with _ | j
    · exact hij rfl
    · obtain ⟨w,hw,_⟩ := hmember j x hy
      change q x = none at hx
      rw [hx] at hw
      contradiction
    · obtain ⟨w,hw,_⟩ := hmember i x hx
      change q x = none at hy
      rw [hy] at hw
      contradiction
    · obtain ⟨w,hw,hi⟩ := hmember i x hx
      obtain ⟨z,hz,hj⟩ := hmember j x hy
      have hwz : w = z := Option.some.inj (hw.symm.trans hz)
      have he : i = j := Subtype.ext (by rw [hwz] at hi; exact hi.symm.trans hj)
      exact hij (congrArg some he)
  have hm : ∀ j, MatchingOn G (B j) := by
    rintro (_ | i)
    · exact hdel
    · exact (hAdj i.val i.property.1).1.2
  exact matchingOn_of_disjoint_cover G _ B hsub hcover hdis hm

/-- Over a field of characteristic different from two, a nonsingular skew matrix
    supported on the quotient certifies a perfect matching there. A matching on
    the deleted fiber then completes the lift to the original vertex set. -/
theorem matchingOn_liftedState_of_supported_det [LinearOrder W]
    {F : Type*} [Field F] (G : SimpleGraph V) (q : V → Option W) (X : Set W)
    [Fintype X] (A : Matrix X X F) (h2 : (2 : F) ≠ 0)
    (hA : A.transpose = -A)
    (hsupport : ∀ a b : X, ¬ (fiberQuotient G q).Adj a.val b.val → A a b = 0)
    (hdet : A.det ≠ 0) (hdel : MatchingOn G (deletedFiber q)) :
    MatchingOn G (liftedState q X) := by
  apply matchingOn_fiberQuotient_lift G q X hdel
  apply (matchingOn_iff_exists_perfectMatching _ _).mpr
  exact exists_perfectMatching_of_supported_det_ne_zero _ A h2 hA hsupport hdet

end MMN
