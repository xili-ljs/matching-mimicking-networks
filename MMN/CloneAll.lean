/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Pairing
import MMN.UniformRepair

/-!
# Simultaneous pair cloning

Eliminate the original internal vertices from a graph with all clone pairs, giving a
common residual matrix for the repair witnesses.
-/

namespace MMN
open scoped Classical

variable {V P : Type*}

/-- Add all copy pairs at once. Copies are optional vertices; there are no
    edges between distinct copy pairs. -/
def cloneAll (G : SimpleGraph V) (u v : P → V) : SimpleGraph (V ⊕ (P × Bool)) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr (p,b) => a ∈ away (u p) (v p) ∧ G.Adj a (if b then v p else u p)
    | .inr (p,b), .inl a => a ∈ away (u p) (v p) ∧ G.Adj a (if b then v p else u p)
    | .inr (p,b), .inr (q,c) => p = q ∧ b ≠ c
  symm := by
    constructor
    rintro (a | ⟨p,b⟩) (x | ⟨q,c⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl := by
    rintro (a | ⟨p,b⟩) h
    · exact G.irrefl h
    · exact h.2 rfl

def oneCloneEmbedding (p : P) : V ⊕ Bool ↪ V ⊕ (P × Bool) where
  toFun := Sum.elim Sum.inl (fun b => .inr (p,b))
  inj' := by
    rintro (x | b) (y | c) h <;> simpa using h

theorem cloneAll_comap_one (G : SimpleGraph V) (u v : P → V) (p : P) :
    (cloneAll G u v).comap (oneCloneEmbedding p) = clonePair G (u p) (v p) := by
  ext x y
  rcases x with x | x <;> rcases y with y | y
  · rfl
  · rfl
  · rfl
  · change (p = p ∧ x ≠ y) ↔ x ≠ y
    exact ⟨And.right, fun h => ⟨rfl,h⟩⟩

/-- The determinant is independent of the decidability implementation for
    equality on its index type. This bridges the pulled-back order and the
    original index instances without changing the matrix. -/
private theorem det_decEq_independent {W F : Type*} [Fintype W] [CommRing F]
    (d d' : DecidableEq W) (A : Matrix W W F) :
    @Matrix.det W d _ F _ A = @Matrix.det W d' _ F _ A := by
  have hd : d = d' := by
    funext x y
    exact Subsingleton.elim _ _
  cases hd
  rfl

/-- A generic Tutte principal minor detects the matching on the range of an
    arbitrary embedding. Pulling back the ambient order avoids sign changes. -/
theorem genericTutte_range_iff {V W : Type*} [LinearOrder V] [Fintype W] [d : DecidableEq W]
    (G : SimpleGraph V) (e : W ↪ V) :
    @Matrix.det W d _ (TutteField V) _ ((genericTutteMatrix G).submatrix e e) ≠ 0 ↔
      MatchingOn G (Set.range e) := by
  classical
  letI ord : LinearOrder W := LinearOrder.lift' e e.injective
  let eo : W ↪o V := ⟨e, by intros; rfl⟩
  have h := genericTutteMatrix_submatrix_det_ne_zero_iff G eo
  change @Matrix.det W (@LinearOrder.toDecidableEq W ord) _ (TutteField V) _
    ((genericTutteMatrix G).submatrix e e) ≠ 0 ↔ HasPerfectMatching (G.comap e) at h
  have hr := matchingOn_comap_embedding e G (Set.range e) (fun _ hx => hx)
  have hp : e ⁻¹' Set.range e = Set.univ := by
    ext x
    simp
  rw [hp] at hr
  have hall : MatchingOn (G.comap e) Set.univ ↔ HasPerfectMatching (G.comap e) := by
    rw [hasPerfectMatching_iff_involution, MatchingOn]
    simp
  have hd := det_decEq_independent d (@LinearOrder.toDecidableEq W ord)
    ((genericTutteMatrix G).submatrix e e)
  rw [hd]
  exact h.trans (hall.symm.trans hr)

section GraphMatrix
variable {k n : ℕ} [Fintype P] [LinearOrder P]

abbrev CloneAmbient (k n : ℕ) (P : Type*) := Vertex k n ⊕ (P × Bool)

/-- A fixed order on the ambient clone universe for the common Tutte matrix. -/
noncomputable local instance cloneAmbientOrder : LinearOrder (CloneAmbient k n P) :=
  LinearOrder.lift' (Fintype.equivFin (CloneAmbient k n P))
    (Fintype.equivFin (CloneAmbient k n P)).injective
def oldInternalIndex : Fin n ↪ CloneAmbient k n P :=
  ⟨fun i => .inl (.inr i), fun _ _ h => by simpa using h⟩

def optionalIndex : Fin k ⊕ (P × Bool) ↪ CloneAmbient k n P where
  toFun := Sum.elim (fun t => .inl (.inl t)) Sum.inr
  inj' := by
    rintro (x | b) (y | c) h <;> simpa using h

def oldStateIndex (X : Finset (Fin k)) : (Fin n ⊕ X) ↪ CloneAmbient k n P where
  toFun := Sum.elim oldInternalIndex (fun t => .inl (.inl t.val))
  inj' := by
    rintro (i | t) (j | s) h
    · change (Sum.inl (Sum.inr i) : CloneAmbient k n P) = Sum.inl (Sum.inr j) at h
      exact congrArg Sum.inl (Sum.inr.inj (Sum.inl.inj h))
    · change (Sum.inl (Sum.inr i) : CloneAmbient k n P) = Sum.inl (Sum.inl s.val) at h
      cases (Sum.inl.inj h)
    · change (Sum.inl (Sum.inl t.val) : CloneAmbient k n P) = Sum.inl (Sum.inr j) at h
      cases (Sum.inl.inj h)
    · change (Sum.inl (Sum.inl t.val) : CloneAmbient k n P) = Sum.inl (Sum.inl s.val) at h
      exact congrArg Sum.inr (Subtype.ext (Sum.inl.inj (Sum.inl.inj h)))

def copyStateIndex (X : Finset (Fin k)) (p : P) :
    (Fin n ⊕ (X ⊕ Bool)) ↪ CloneAmbient k n P where
  toFun := Sum.elim oldInternalIndex (optionalIndex ∘ borderIndex X p)
  inj' := by
    rintro (i | (t | b)) (j | (s | c)) h
    · change (Sum.inl (Sum.inr i) : CloneAmbient k n P) = Sum.inl (Sum.inr j) at h
      exact congrArg Sum.inl (Sum.inr.inj (Sum.inl.inj h))
    · change (Sum.inl (Sum.inr i) : CloneAmbient k n P) = Sum.inl (Sum.inl s.val) at h
      cases (Sum.inl.inj h)
    · change (Sum.inl (Sum.inr i) : CloneAmbient k n P) = Sum.inr (p,c) at h
      cases h
    · change (Sum.inl (Sum.inl t.val) : CloneAmbient k n P) = Sum.inl (Sum.inr j) at h
      cases (Sum.inl.inj h)
    · change (Sum.inl (Sum.inl t.val) : CloneAmbient k n P) = Sum.inl (Sum.inl s.val) at h
      exact congrArg (fun x => Sum.inr (Sum.inl x))
        (Subtype.ext (Sum.inl.inj (Sum.inl.inj h)))
    · change (Sum.inl (Sum.inl t.val) : CloneAmbient k n P) = Sum.inr (p,c) at h
      cases h
    · change (Sum.inr (p,b) : CloneAmbient k n P) = Sum.inl (Sum.inr j) at h
      cases h
    · change (Sum.inr (p,b) : CloneAmbient k n P) = Sum.inl (Sum.inl s.val) at h
      cases h
    · change (Sum.inr (p,b) : CloneAmbient k n P) = Sum.inr (p,c) at h
      exact congrArg (fun x => Sum.inr (Sum.inr x)) (congrArg Prod.snd (Sum.inr.inj h))

/-- The full residual matrix on terminals and every optional copy. -/
noncomputable def cloneResidual (G : SimpleGraph (Vertex k n)) (u v : P → Vertex k n) :
    Matrix (Fin k ⊕ (P × Bool)) (Fin k ⊕ (P × Bool)) (TutteField (CloneAmbient k n P)) :=
  principalSchur (genericTutteMatrix (cloneAll G u v)) oldInternalIndex optionalIndex

/-- Both original and one-copy state restrictions use the same mandatory
    block and therefore the same rational-function coefficient field. -/
theorem cloneResidual_state_iff (G : SimpleGraph (Vertex k n)) (u v : P → Vertex k n)
    (hG : Feasible G ∅) :
    (cloneResidual G u v).transpose = -cloneResidual G u v ∧
    (∀ X : Finset (Fin k),
      ((cloneResidual G u v).submatrix (terminalIndex X) (terminalIndex X)).det ≠ 0 ↔ Feasible G X) ∧
    (∀ (X : Finset (Fin k)) (p : P),
      ((cloneResidual G u v).submatrix (borderIndex X p) (borderIndex X p)).det ≠ 0 ↔
      MatchingOn (clonePair G (u p) (v p)) (cloneState (retained (n := n) X))) := by
  classical
  let H := cloneAll G u v
  let A := genericTutteMatrix H
  let e : Vertex k n ↪ CloneAmbient k n P := ⟨Sum.inl,Sum.inl_injective⟩
  have he : H.comap e = G := by
    ext x y
    rfl
  have hOldRange (X : Finset (Fin k)) : Set.range (oldStateIndex (n := n) (P := P) X) =
      e '' retained (n := n) X := by
    ext z
    constructor
    · rintro ⟨(i | t),rfl⟩
      · exact ⟨.inr i,trivial,rfl⟩
      · exact ⟨.inl t.val,t.property,rfl⟩
    · rintro ⟨(t | i),ht,rfl⟩
      · exact ⟨.inr ⟨t,ht⟩,rfl⟩
      · exact ⟨.inl i,rfl⟩
  have hOldMatch (X : Finset (Fin k)) :
      MatchingOn H (e '' retained (n := n) X) ↔ Feasible G X := by
    have hr := matchingOn_comap_embedding e H (e '' retained (n := n) X) (by rintro _ ⟨z,_,rfl⟩; exact ⟨z,rfl⟩)
    rw [Set.preimage_image_eq _ e.injective,he] at hr
    exact hr.symm.trans (feasible_iff_matchingOn G X).symm
  have hIntRange : Set.range (oldInternalIndex (k := k) (n := n) (P := P)) = e '' retained ∅ := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨.inr i,trivial,rfl⟩
    · rintro ⟨(t | i),ht,rfl⟩
      · change t ∈ (∅ : Finset (Fin k)) at ht
        have hn : ¬ t ∈ (∅ : Finset (Fin k)) := by simp
        exact False.elim (hn ht)
      · exact ⟨i,rfl⟩
  have hInv : (A.submatrix oldInternalIndex oldInternalIndex).det ≠ 0 := by
    change ((genericTutteMatrix H).submatrix oldInternalIndex oldInternalIndex).det ≠ 0
    apply (genericTutte_range_iff H oldInternalIndex).mpr
    rw [hIntRange]
    exact (hOldMatch ∅).mpr hG
  have hA : A.transpose = -A := genericTutteMatrix_transpose H
  refine ⟨principalSchur_transpose A oldInternalIndex optionalIndex hA hInv,?_,?_⟩
  · intro X
    change ((principalSchur A oldInternalIndex optionalIndex).submatrix (terminalIndex X) (terminalIndex X)).det ≠ 0 ↔ _
    rw [principalSchur_submatrix, ← det_ne_zero_principalSchur_iff A oldInternalIndex _ hA hInv]
    change ((genericTutteMatrix H).submatrix (oldStateIndex X) (oldStateIndex X)).det ≠ 0 ↔ _
    rw [genericTutte_range_iff H (oldStateIndex X),hOldRange]
    exact hOldMatch X
  · intro X p
    let ep : Vertex k n ⊕ Bool ↪ CloneAmbient k n P := oneCloneEmbedding p
    let S := cloneState (retained (n := n) X)
    have hRange : Set.range (copyStateIndex (n := n) X p) = ep '' S := by
      ext z
      constructor
      · rintro ⟨(i | (t | b)),rfl⟩
        · exact ⟨.inl (.inr i),trivial,rfl⟩
        · exact ⟨.inl (.inl t.val),t.property,rfl⟩
        · exact ⟨.inr b,trivial,rfl⟩
      · rintro ⟨((t | i) | b),h,rfl⟩
        · exact ⟨.inr (.inl ⟨t,h⟩),rfl⟩
        · exact ⟨.inl i,rfl⟩
        · exact ⟨.inr (.inr b),rfl⟩
    have hr := matchingOn_comap_embedding ep H (ep '' S) (by rintro _ ⟨z,_,rfl⟩; exact ⟨z,rfl⟩)
    rw [Set.preimage_image_eq _ ep.injective] at hr
    have hep : H.comap ep = clonePair G (u p) (v p) := cloneAll_comap_one G u v p
    rw [hep] at hr
    change ((principalSchur A oldInternalIndex optionalIndex).submatrix (borderIndex X p) (borderIndex X p)).det ≠ 0 ↔ _
    rw [principalSchur_submatrix, ← det_ne_zero_principalSchur_iff A oldInternalIndex _ hA hInv]
    change ((genericTutteMatrix H).submatrix (copyStateIndex X p) (copyStateIndex X p)).det ≠ 0 ↔ _
    rw [genericTutte_range_iff H (copyStateIndex X p),hRange]
    exact hr.symm
end GraphMatrix
end MMN
