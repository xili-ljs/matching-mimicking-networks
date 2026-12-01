/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.LayoutSupport
import MMN.RetainedQuotient

/-!
# Compression and extremality

Transfer the selected matrix support to the original graph. Extremality forces an
admissible collapse to be the identity.
-/

set_option maxHeartbeats 1000000

namespace MMN
open scoped Classical

/-- An extremal graph admits no nontrivial idempotent collapse fixing the terminals when
    the support graph satisfies the stated closure, fiber-matching and state-preservation
    conditions. -/
theorem extremal_collapse_identity {k n : ℕ} (G P : SimpleGraph (Vertex k n))
    (hG : IsExtremal G) (cv : Vertex k n → Vertex k n)
    (hid : ∀ x, cv (cv x) = cv x)
    (ht : ∀ t : Fin k, cv (.inl t) = .inl t)
    (hi : ∀ i : Fin n, ∃ j : Fin n, cv (.inr i) = .inr j)
    (hcl : ∀ x y, cv x = x → P.Adj x y → cv y = y)
    (hed : ∀ x y, cv x = x → cv y = y → P.Adj x y →
      MatchingOn G ({v | cv v = x} ∪ {v | cv v = y}))
    (hforward : ∀ X : Finset (Fin k), MatchingOn G (retained X) →
      MatchingOn P (retained X)) : ∀ x, cv x = x := by
  classical
  let keep : Finset (Fin n) := Finset.univ.filter (fun i => cv (.inr i) = .inr i)
  have hkeep (i : Fin n) : i ∈ keep ↔ cv (.inr i) = .inr i := by
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).2
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  let j (i : Fin n) : Fin n := Classical.choose (hi i)
  have hj (i : Fin n) : cv (.inr i) = .inr (j i) := Classical.choose_spec (hi i)
  have hjkeep (i : Fin n) : j i ∈ keep := by
    apply (hkeep (j i)).mpr
    have h := hid (.inr i)
    rw [hj i] at h
    exact h
  let r : Fin n → ↥keep := fun i => ⟨j i, hjkeep i⟩
  let q : Vertex k n → Option (Fin k ⊕ ↥keep) := collapseToKeep (k := k) keep r
  let e : (Fin k ⊕ ↥keep) ↪ Vertex k n := keptEmbedding (k := k) keep
  have hq (x : Vertex k n) : Option.map e (q x) = some (cv x) := by
    cases x with
    | inl t =>
      change some (Sum.inl t) = some (cv (.inl t))
      exact congrArg some (ht t).symm
    | inr i =>
      change some (Sum.inr (j i)) = some (cv (.inr i))
      exact congrArg some (hj i).symm
  have hfix (u : Fin k ⊕ ↥keep) : cv (e u) = e u := by
    cases u with
    | inl t => exact ht t
    | inr i => exact (hkeep i.val).mp i.prop
  have hrange (x : Vertex k n) : x ∈ Set.range e ↔ cv x = x := by
    constructor
    · rintro ⟨u, rfl⟩
      exact hfix u
    · intro hx
      cases x with
      | inl t => exact ⟨.inl t, rfl⟩
      | inr i => exact ⟨.inr ⟨i, (hkeep i).mpr hx⟩, rfl⟩
  have hFiber (u : Fin k ⊕ ↥keep) :
      compressionFiber q u = {x | cv x = e u} := by
    ext x
    change (q x = some u) ↔ cv x = e u
    constructor
    · intro hx
      have he := hq x
      rw [hx] at he
      change some (e u) = some (cv x) at he
      exact (Option.some.inj he).symm
    · intro hx
      have he := hq x
      rw [hx] at he
      have hm : Function.Injective (Option.map (fun v : Fin k ⊕ ↥keep => e v)) := by
        intro x y heq
        cases x with
        | none =>
          cases y with
          | none => rfl
          | some v => cases heq
        | some u =>
          cases y with
          | none => cases heq
          | some v =>
            exact congrArg some (e.injective (Option.some.inj heq))
      exact hm he
  have hclosed : ∀ x ∈ Set.range e, ∀ y, P.Adj x y → y ∈ Set.range e := by
    intro x hx y hxy
    exact (hrange y).mpr (hcl x y ((hrange x).mp hx) hxy)
  have hedge : ∀ u v : Fin k ⊕ ↥keep, P.Adj (e u) (e v) → (fiberQuotient G q).Adj u v := by
    intro u v h
    change u ≠ v ∧ MatchingOn G (compressionFiber q u ∪ compressionFiber q v)
    refine ⟨fun he => h.ne (congrArg (fun z => e z) he), ?_⟩
    rw [hFiber u, hFiber v]
    exact hed (e u) (e v) (hfix u) (hfix v) h
  have hall : keep = Finset.univ :=
    extremal_no_omission_of_padded G hG keep r P hclosed hedge hforward
  intro x
  cases x with
  | inl t => exact ht t
  | inr i =>
    apply (hkeep i).mp
    rw [hall]
    exact Finset.mem_univ i

end MMN


namespace MMN
open scoped Classical

-- Work in the ambient vertex type of the regular layout.
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} {S I : Set V} {C : OddBarrier G S}
variable {f : V → V} {k : ℕ}

namespace RegularLayout

/-- Transport the explicit coordinate collapse to the original labelled graph. -/
noncomputable def collapseV (L : RegularLayout (I := I) C f k)
    (B : Finset L.Roots) (x : V) : V :=
  (L.e : L.Coords ≃ V)
    ((L.collapse B : L.Coords → L.Coords) (L.e.symm x))

theorem collapseV_idem (L : RegularLayout (I := I) C f k)
    (B : Finset L.Roots) (x : V) : L.collapseV B (L.collapseV B x) = L.collapseV B x := by
  simp only [collapseV, Equiv.symm_apply_apply, L.collapse_idem]

/-- Only vertices of I can move, and their images stay in I. -/
theorem collapseV_eq_or_internal (L : RegularLayout (I := I) C f k)
    (B : Finset L.Roots) (x : V) :
    L.collapseV B x = x ∨ (x ∈ I ∧ L.collapseV B x ∈ I) := by
  rcases L.collapse_cases B (L.e.symm x) with h | ⟨i,r,hi,hl,hr,hc⟩
  · left
    unfold collapseV
    rw [h, Equiv.apply_symm_apply]
  · right
    have hx : x = L.e (.inl i) := (L.e.symm_apply_eq).mp hi
    constructor
    · rw [hx, L.eJ]
      exact L.Jinternal i.prop
    · unfold collapseV
      rw [hc, L.eR]
      exact L.blockInternal r (L.rootD r)

theorem collapseV_fixed_iff (L : RegularLayout (I := I) C f k)
    (B : Finset L.Roots) (x : V) :
    L.collapseV B x = x ↔ L.collapse B (L.e.symm x) = L.e.symm x := by
  unfold collapseV
  constructor
  · intro h
    apply L.e.injective
    rw [Equiv.apply_symm_apply]
    exact h
  · intro h
    rw [h, Equiv.apply_symm_apply]

/-- Identify the ambient collapse fibers with the coordinate fibers. -/
theorem collapseV_fiber (L : RegularLayout (I := I) C f k)
    (B : Finset L.Roots) (v : V) :
    {x | L.collapseV B x = v} = L.fiberAt B (L.e.symm v) := by
  ext x
  simp only [Set.mem_setOf_eq, collapseV, fiberAt]
  constructor
  · intro h
    apply L.e.injective
    rw [Equiv.apply_symm_apply]
    exact h
  · intro h
    rw [h, Equiv.apply_symm_apply]

/-- Transport support closure to the ambient vertices. -/
theorem collapseV_closed (L : RegularLayout (I := I) C f k)
    (hI : I ⊆ S)
    (B : Finset L.Roots) (a : L.Roots → FieldExt V)
    (x y : V) (hx : L.collapseV B x = x)
    (hxy : (L.support B a).Adj x y) : L.collapseV B y = y := by
  have hx' := (L.collapseV_fixed_iff B x).mp hx
  have hxy' : (L.support B a).Adj (L.e (L.e.symm x)) (L.e (L.e.symm y)) := by
    simpa only [Equiv.apply_symm_apply] using hxy
  exact (L.collapseV_fixed_iff B y).mpr
    (L.collapse_closed hI B a (L.e.symm x) (L.e.symm y) hx' hxy')

/-- A surviving support edge gives a matching on the union of its two fibers. -/
theorem collapseV_edge (L : RegularLayout (I := I) C f k)
    (hI : I ⊆ S) (hf : Function.Involutive f)
    (B : Finset L.Roots) (a : L.Roots → FieldExt V) (ha : ∀ r ∈ B, a r ≠ 0)
    (x y : V) (hx : L.collapseV B x = x) (hy : L.collapseV B y = y)
    (hxy : (L.support B a).Adj x y) :
    MatchingOn G ({v | L.collapseV B v = x} ∪ {v | L.collapseV B v = y}) := by
  have hx' := (L.collapseV_fixed_iff B x).mp hx
  have hy' := (L.collapseV_fixed_iff B y).mp hy
  have hxy' : (L.support B a).Adj (L.e (L.e.symm x)) (L.e (L.e.symm y)) := by
    simpa only [Equiv.apply_symm_apply] using hxy
  have hm := L.kept_edge_witness hI hf B a ha (L.e.symm x) (L.e.symm y) hx' hy' hxy'
  rw [L.collapseV_fiber B x, L.collapseV_fiber B y]
  exact hm

/-- Turn an identity on ambient vertices into an identity on coordinates. -/
theorem collapse_coords_fixed (L : RegularLayout (I := I) C f k)
    (B : Finset L.Roots) (hcv : ∀ x : V, L.collapseV B x = x) :
    ∀ z : L.Coords, L.collapse B z = z := by
  intro z
  have h := (L.collapseV_fixed_iff B (L.e z)).mp (hcv (L.e z))
  simpa only [Equiv.symm_apply_apply] using h

/-- If the collapse is the identity, every omitted regular block consists of its root
    alone. -/
theorem omitted_block_singleton (L : RegularLayout (I := I) C f k)
    (B : Finset L.Roots) (hfix : ∀ z, L.collapse B z = z)
    (r : L.Roots) (hn : r ∉ B) : C.D r.val = {f (L.a r)} := by
  classical
  ext x
  constructor
  · intro hx
    rcases L.blockCover r hx with hJ | hroot
    · let i : ↥L.J := ⟨x,hJ⟩
      have hlabel : L.label i = some r := (L.label_iff i r).mpr hx
      have hc : L.collapse B (.inl i) = .inr (.inr r) := by
        simp only [collapse, hlabel, if_neg hn]
      have he := (hfix (.inl i)).symm.trans hc
      cases he
    · exact Finset.mem_singleton.mpr hroot
  · intro hx
    have he := Finset.mem_singleton.mp hx
    rw [he]
    exact L.rootD r

/-- If the coordinate collapse is the identity, the number of nonsingleton regular blocks
    is at most the number of selected blocks. -/
theorem regular_large_le_selected (L : RegularLayout (I := I) C f k)
    (B : Finset L.Roots) (hfix : ∀ z, L.collapse B z = z) :
    regularLargeCount C I f ≤ B.card := by
  classical
  unfold regularLargeCount
  apply Finset.card_le_card
  intro r hr
  by_contra hn
  have hs := L.omitted_block_singleton B hfix r hn
  exact (Finset.mem_filter.mp hr).2 (by rw [hs, Finset.card_singleton])

end RegularLayout
end MMN
