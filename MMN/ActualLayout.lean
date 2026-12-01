/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.ActualBoundary
import MMN.RepairCountBridge

/-!
# Regular-block layout

Organize the matched interiors, roots, partners, and remaining boundary into coordinates
for two-stage elimination.
-/

set_option maxHeartbeats 1000000

namespace MMN
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The partition and coordinate embeddings used in the padded matrix argument. `R` indexes
    the regular odd blocks. -/
structure RegularLayout {G : SimpleGraph V} {S I : Set V}
    (C : OddBarrier G S) (f : V → V) (k : ℕ) where
  J : Finset V
  W : Finset V
  a : regularOdd C I f → V
  e : (↥J ⊕ (((regularOdd C I f) ⊕ ↥W) ⊕ (regularOdd C I f))) ≃ V
  label : ↥J → Option (regularOdd C I f)
  eJ : ∀ i, e (.inl i) = i.val
  eW : ∀ w, e (.inr (.inl (.inr w))) = w.val
  eA : ∀ r, e (.inr (.inl (.inl r))) = a r
  eR : ∀ r, e (.inr (.inr r)) = f (a r)
  aB : ∀ r : regularOdd C I f, a r ∈ internalBarrier C I
  rootD : ∀ r : regularOdd C I f, f (a r) ∈ C.D r.val
  blockInternal : ∀ r : regularOdd C I f, (C.D r.val : Set V) ⊆ I
  Jinternal : (↑J : Set V) ⊆ I
  Joutside : ∀ x ∈ J, x ∉ internalBarrier C I
  Wcard : W.card ≤ 5*k
  Jmate : ∀ x ∈ J, G.Adj x (f x) ∧ f x ∈ J
  blockCover : ∀ r : regularOdd C I f, (C.D r.val : Set V) ⊆ (J : Set V) ∪ {f (a r)}
  label_iff : ∀ (i : ↥J) (r : regularOdd C I f), label i = some r ↔ i.val ∈ C.D r.val

/-- Construct the four disjoint classes using the given internal matching. -/
theorem exists_regular_layout {G : SimpleGraph V} {S I : Set V}
    (C : OddBarrier G S) (T : Finset V) (k : ℕ)
    (hT : ∀ x : V, x ∈ T ↔ x ∉ I) (hTk : T.card ≤ k)
    (hI : I ⊆ S) (f : V → V) (hf : Function.Involutive f)
    (hm : ∀ x ∈ I, G.Adj x (f x) ∧ f x ∈ I) :
    Nonempty (RegularLayout (I := I) C f k) := by
  classical
  let R := regularOdd C I f
  let B := internalBarrier C I
  obtain ⟨a,ha,har⟩ := regular_roots_exist C hI f hf hm
  let root (r : R) := f (a r)
  let A : Finset V := Finset.univ.image a
  let U : Finset V := Finset.univ.image root
  let blocks : Finset V := R.biUnion C.D
  let rest : Finset V := Finset.univ.filter (fun x => x ∈ I) \ (B ∪ blocks)
  let E := rest.filter (fun x => f x ∈ B)
  let W := T ∪ (B \ A) ∪ E
  let J := Finset.univ \ (W ∪ A ∪ U)
  have hA (x : V) : x ∈ A ↔ ∃ r : R, a r = x := by simp [A, R]
  have hU (x : V) : x ∈ U ↔ ∃ r : R, root r = x := by simp [U]
  have hB (x : V) : x ∈ B ↔ x ∈ C.B ∧ x ∈ I := Finset.mem_filter
  have hblock (x : V) : x ∈ blocks ↔ ∃ r : R, x ∈ C.D r.val := by
    constructor
    · intro hx
      obtain ⟨c,hc,hd⟩ := Finset.mem_biUnion.mp hx
      exact ⟨⟨c,hc⟩,hd⟩
    · rintro ⟨c,hc⟩
      exact Finset.mem_biUnion.mpr ⟨c.val,c.prop,hc⟩
  have hroot (r : R) : root r ∈ C.D r.val := (har r).2.2.1
  have hAsub : A ⊆ B := by
    intro x hx
    obtain ⟨r,rfl⟩ := (hA x).mp hx
    exact (har r).2.1
  have hblockI (x : V) (hx : x ∈ blocks) : x ∈ I := by
    obtain ⟨r,hr⟩ := (hblock x).mp hx
    exact (har r).2.2.2.1 hr
  have hblockB (x : V) (hx : x ∈ blocks) : x ∉ B := by
    obtain ⟨r,hr⟩ := (hblock x).mp hx
    exact fun hb => C.Dout r.val x hr ((hB x).mp hb).1
  have hUblocks : U ⊆ blocks := by
    intro x hx
    obtain ⟨r,rfl⟩ := (hU x).mp hx
    exact (hblock _).mpr ⟨r,hroot r⟩
  have hEmem (x : V) : x ∈ E ↔ x ∈ I ∧ x ∉ B ∧ x ∉ blocks ∧ f x ∈ B := by
    simp only [E,rest,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_union,Finset.mem_univ,true_and]
    tauto
  have hWmem (x : V) : x ∈ W ↔ x ∈ T ∨ (x ∈ B ∧ x ∉ A) ∨ x ∈ E := by
    simp only [W,Finset.mem_union,Finset.mem_sdiff]; tauto
  have hWA (x : V) (hx : x ∈ A) : x ∉ W := by
    have hb := hAsub hx
    intro hw
    rcases (hWmem x).mp hw with ht | ⟨_,hn⟩ | he
    · exact (hT x).mp ht ((hB x).mp hb).2
    · exact hn hx
    · exact ((hEmem x).mp he).2.1 hb
  have hWU (x : V) (hx : x ∈ U) : x ∉ W := by
    have hd := hUblocks hx
    intro hw
    rcases (hWmem x).mp hw with ht | ⟨hb,_⟩ | he
    · exact (hT x).mp ht (hblockI x hd)
    · exact hblockB x hd hb
    · exact ((hEmem x).mp he).2.2.1 hd
  have hAU (x : V) (hx : x ∈ A) : x ∉ U :=
    fun hu => hblockB x (hUblocks hu) (hAsub hx)
  have hJmem (x : V) : x ∈ J ↔ x ∈ I ∧ x ∉ B ∧ x ∉ U ∧ x ∉ E := by
    constructor
    · intro hx
      have h := (Finset.mem_sdiff.mp hx).2
      have hw : x ∉ W := fun hx => h (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      have ha' : x ∉ A := fun hx => h (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
      have hu : x ∉ U := fun hx => h (Finset.mem_union_right _ hx)
      have hi : x ∈ I := by by_contra hn; exact hw ((hWmem x).mpr (Or.inl ((hT x).mpr hn)))
      exact ⟨hi,fun hb => hw ((hWmem x).mpr (Or.inr (Or.inl ⟨hb,ha'⟩))),hu,
        fun he => hw ((hWmem x).mpr (Or.inr (Or.inr he)))⟩
    · rintro ⟨hi,hb,hu,he⟩
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simp only [Finset.mem_union,not_or]
      refine ⟨⟨?_,fun ha' => hb (hAsub ha')⟩,hu⟩
      intro hw
      rcases (hWmem x).mp hw with ht | ⟨hb',_⟩ | he'
      · exact (hT x).mp ht hi
      · exact hb hb'
      · exact he he'
  have hcover (r : R) (x : V) (hx : x ∈ C.D r.val) : x ∈ J ∨ x = root r := by
    by_cases he : x = root r
    · exact Or.inr he
    · left
      have hd := (hblock x).mpr ⟨r,hx⟩
      refine (hJmem x).mpr ⟨hblockI x hd,hblockB x hd,?_,fun he' => ((hEmem x).mp he').2.2.1 hd⟩
      intro hu
      obtain ⟨s,hs⟩ := (hU x).mp hu
      have hrs : r = s := by
        by_contra hn
        exact Finset.disjoint_left.mp (C.Ddis r.val s.val (fun he => hn (Subtype.ext he))) hx
          (hs ▸ hroot s)
      subst s
      exact he hs.symm
  have hjmate (x : V) (hx : x ∈ J) : G.Adj x (f x) ∧ f x ∈ J := by
    have hx' := (hJmem x).mp hx
    have hm' := hm x hx'.1
    have hfb : f x ∉ B := by
      intro hb
      by_cases hd : x ∈ blocks
      · obtain ⟨r,hr⟩ := (hblock x).mp hd
        have hcross : f x ∈ crossingEndpoints C I f r.val :=
          Finset.mem_filter.mpr ⟨hb,by rw [hf]; exact hr⟩
        have he : f x = a r := by simpa only [(har r).1,Finset.mem_singleton] using hcross
        apply hx'.2.2.1
        exact (hU x).mpr ⟨r,by dsimp [root]; rw [← he,hf]⟩
      · exact hx'.2.2.2 ((hEmem x).mpr ⟨hx'.1,hx'.2.1,hd,hb⟩)
    refine ⟨hm'.1,(hJmem (f x)).mpr ⟨hm'.2,hfb,?_,?_⟩⟩
    · intro hu
      obtain ⟨r,hr⟩ := (hU (f x)).mp hu
      have he : a r = x := hf.injective hr
      exact hx'.2.1 (he ▸ (har r).2.1)
    · intro he
      have hb := ((hEmem (f x)).mp he).2.2.2
      rw [hf] at hb
      exact hx'.2.1 hb
  let g : (J ⊕ ((R ⊕ W) ⊕ R)) → V
    | .inl j => j.val
    | .inr (.inl (.inl r)) => a r
    | .inr (.inl (.inr w)) => w.val
    | .inr (.inr r) => root r
  have hJnot (j : J) : j.val ∉ W ∧ j.val ∉ A ∧ j.val ∉ U := by
    have h := (Finset.mem_sdiff.mp j.prop).2
    simpa only [Finset.mem_union,not_or,and_assoc] using h
  have hinj : Function.Injective g := by
    intro x y h
    rcases x with j | ((r | w) | r) <;> rcases y with j' | ((r' | w') | r')
    all_goals dsimp only [g] at h
    all_goals first
      | exact congrArg Sum.inl (Subtype.ext h)
      | exact congrArg (fun r => Sum.inr (Sum.inl (Sum.inl r))) (ha h)
      | exact congrArg (fun w => Sum.inr (Sum.inl (Sum.inr w))) (Subtype.ext h)
      | exact congrArg (fun r => Sum.inr (Sum.inr r)) (ha (hf.injective h))
      | exfalso; exact (hJnot j).2.1 (h.symm ▸ (hA _).mpr ⟨r',rfl⟩)
      | exfalso; exact (hJnot j).1 (h.symm ▸ w'.prop)
      | exfalso; exact (hJnot j).2.2 (h.symm ▸ (hU _).mpr ⟨r',rfl⟩)
      | exfalso; exact (hJnot j').2.1 (h ▸ (hA _).mpr ⟨r,rfl⟩)
      | exfalso; exact (hJnot j').1 (h ▸ w.prop)
      | exfalso; exact (hJnot j').2.2 (h ▸ (hU _).mpr ⟨r,rfl⟩)
      | exfalso; exact hWA _ ((hA _).mpr ⟨r,rfl⟩) (h.symm ▸ w'.prop)
      | exfalso; exact hWA _ ((hA _).mpr ⟨r',rfl⟩) (h ▸ w.prop)
      | exfalso; exact hAU _ ((hA _).mpr ⟨r,rfl⟩) (h.symm ▸ (hU _).mpr ⟨r',rfl⟩)
      | exfalso; exact hAU _ ((hA _).mpr ⟨r',rfl⟩) (h ▸ (hU _).mpr ⟨r,rfl⟩)
      | exfalso; exact hWU _ ((hU _).mpr ⟨r,rfl⟩) (h.symm ▸ w'.prop)
      | exfalso; exact hWU _ ((hU _).mpr ⟨r',rfl⟩) (h ▸ w.prop)
  have hsurj : Function.Surjective g := by
    intro x
    by_cases hw : x ∈ W
    · exact ⟨.inr (.inl (.inr ⟨x,hw⟩)),rfl⟩
    by_cases ha' : x ∈ A
    · obtain ⟨r,rfl⟩ := (hA x).mp ha'
      exact ⟨.inr (.inl (.inl r)),rfl⟩
    by_cases hu : x ∈ U
    · obtain ⟨r,rfl⟩ := (hU x).mp hu
      exact ⟨.inr (.inr r),rfl⟩
    have hj : x ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simp [hw,ha',hu]⟩
    exact ⟨.inl ⟨x,hj⟩,rfl⟩
  let e := Equiv.ofBijective g ⟨hinj,hsurj⟩
  let label (i : J) : Option R := if h : ∃ r : R, i.val ∈ C.D r.val then some (Classical.choose h) else none
  have hl (i : J) (r : R) : label i = some r ↔ i.val ∈ C.D r.val := by
    unfold label
    split_ifs with h
    · have hc := Classical.choose_spec h
      constructor
      · intro he
        rw [← Option.some.inj he]; exact hc
      · intro hr
        congr 1
        by_contra hn
        exact Finset.disjoint_left.mp (C.Ddis _ _ (fun he => hn (Subtype.ext he))) hc hr
    · exact ⟨fun he => False.elim he, fun hr => False.elim (h ⟨r,hr⟩)⟩
  have hcard : W.card ≤ 5*k := actual_boundary_budget C T k hI
    (fun x _ hx => (hT x).mpr hx) hTk f hf hm a ha har
  refine ⟨⟨J,W,a,e,label,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun r => (har r).2.1,hroot,fun r => (har r).2.2.2.1,fun x hx => ((hJmem x).mp hx).1,
    fun x hx => ((hJmem x).mp hx).2.1,hcard,hjmate,?_,hl⟩⟩
  intro r x hx
  exact hcover r x hx

end MMN
