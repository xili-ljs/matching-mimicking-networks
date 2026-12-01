/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.GridExchange
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Prod

/-!
# Bipartite grid instance

The left side has `2*m` source slots and `m*m` cell slots; the right side has `4*m`
terminals and `m*m` private cell vertices. Thus there are `2*m + 2*m*m` internal
vertices. The feasible states encode exchanges of source and sink labels.
-/

namespace MMN

section Bipartite

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq R]

/-- The bipartite graph of a relation, with disjoint left and right types. -/
def relationGraph (E : L → R → Prop) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl a, .inr b => E a b
    | .inr b, .inl a => E a b
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

/-- All left vertices and the specified right vertices are retained. -/
def relationActive (T : Finset R) : Set (L ⊕ R) :=
  {v | match v with | .inl _ => True | .inr r => r ∈ T}

/-- Perfect matchings of a bipartite graph are exactly relation-respecting
bijections between the retained sides. -/
theorem relation_matching_iff (E : L → R → Prop) (T : Finset R) :
    MatchingOn (relationGraph E) (relationActive (L := L) T) ↔
      ∃ e : L ≃ T, ∀ a, E a (e a).val := by
  classical
  constructor
  · rintro ⟨p,hp,ha⟩
    have hr (a : L) : ∃ b : R, p (.inl a) = .inr b ∧ b ∈ T ∧ E a b := by
      have h := ha (.inl a) trivial
      cases he : p (.inl a) with
      | inl b => rw [he] at h; exact False.elim h.1
      | inr b => rw [he] at h; exact ⟨b,rfl,h.2,h.1⟩
    let f (a : L) : T := ⟨Classical.choose (hr a),(Classical.choose_spec (hr a)).2.1⟩
    have hf (a : L) : p (.inl a) = .inr (f a).val := (Classical.choose_spec (hr a)).1
    have hi : Function.Injective f := by
      intro a b h
      have he : p (.inl a) = p (.inl b) := by rw [hf,hf,h]
      exact Sum.inl.inj (hp.injective he)
    have hs : Function.Surjective f := by
      intro b
      have h := ha (.inr b.val) b.prop
      cases he : p (.inr b.val) with
      | inr c => rw [he] at h; exact False.elim h.1
      | inl a =>
        have hpa : p (.inl a) = .inr b.val := by rw [← he,hp]
        exact ⟨a,Subtype.ext (Sum.inr.inj ((hf a).symm.trans hpa))⟩
    exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,fun a => (Classical.choose_spec (hr a)).2.2⟩
  · rintro ⟨e,he⟩
    let p : L ⊕ R → L ⊕ R := fun v => match v with
      | .inl a => .inr (e a).val
      | .inr b => if h : b ∈ T then .inl (e.symm ⟨b,h⟩) else .inr b
    apply matchingOn_of_localInvolution p
    · rintro (a|b) h
      · simp [p,(e a).prop]
      · change b ∈ T at h
        simp [p,h]
    · rintro (a|b) h
      · exact ⟨he a,(e a).prop⟩
      · change b ∈ T at h
        have hh := he (e.symm ⟨b,h⟩)
        simpa [p,h,relationGraph,relationActive] using hh

end Bipartite

/-- Two labels per row or column, and a separate index for each grid cell. -/
abbrev GridLabel (m : ℕ) := Fin m × Bool
abbrev GridCell (m : ℕ) := Fin m × Fin m
abbrev GridTerminal (m : ℕ) := GridLabel m ⊕ GridLabel m
abbrev GridLeft (m : ℕ) := GridLabel m ⊕ GridCell m
abbrev GridRight (m : ℕ) := GridTerminal m ⊕ GridCell m

/-- The left source slot may keep its label or use a cell in its row.
A cell slot may keep its private vertex or use a sink in its column. -/
def gridRelation {m : ℕ} : GridLeft m → GridRight m → Prop
  | .inl a, .inl (.inl b) => a = b
  | .inl a, .inr c => a.1 = c.1
  | .inr c, .inr d => c = d
  | .inr c, .inl (.inr b) => c.2 = b.1
  | _, _ => False

private def gridTermEmbedding (m : ℕ) : GridTerminal m ↪ GridRight m :=
  ⟨Sum.inl,Sum.inl_injective⟩
private def gridCellEmbedding (m : ℕ) : GridCell m ↪ GridRight m :=
  ⟨Sum.inr,Sum.inr_injective⟩

/-- Retain the selected terminal labels and every private cell vertex. -/
def gridRightState {m : ℕ} (T : Finset (GridTerminal m)) : Finset (GridRight m) :=
  T.map (gridTermEmbedding m) ∪ Finset.univ.map (gridCellEmbedding m)

@[simp] theorem gridRightState_inl {m : ℕ} (T : Finset (GridTerminal m)) (t : GridTerminal m) :
    Sum.inl t ∈ gridRightState T ↔ t ∈ T := by
  simp [gridRightState,gridTermEmbedding,gridCellEmbedding,Finset.mem_map]

@[simp] theorem gridRightState_inr {m : ℕ} (T : Finset (GridTerminal m)) (c : GridCell m) :
    Sum.inr c ∈ gridRightState T := by
  simp [gridRightState,gridCellEmbedding,Finset.mem_map]

theorem gridRightState_card {m : ℕ} (T : Finset (GridTerminal m)) :
    (gridRightState T).card = T.card + m*m := by
  have hd : Disjoint (T.map (gridTermEmbedding m))
      (Finset.univ.map (gridCellEmbedding m)) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨c,_,hc⟩ := Finset.mem_map.mp hw
    cases hc
  rw [gridRightState,Finset.card_union_of_disjoint hd,Finset.card_map,Finset.card_map]
  simp

/-- The terminal state after moving labels from the first group to the second. -/
def gridState {m : ℕ} (A B : Finset (GridLabel m)) : Finset (GridTerminal m) :=
  Aᶜ.map ⟨Sum.inl,Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr,Sum.inr_injective⟩

@[simp] theorem mem_gridState_source {m : ℕ} (A B : Finset (GridLabel m)) (a : GridLabel m) :
    Sum.inl a ∈ gridState A B ↔ a ∉ A := by simp [gridState,Finset.mem_map]

@[simp] theorem mem_gridState_sink {m : ℕ} (A B : Finset (GridLabel m)) (b : GridLabel m) :
    Sum.inr b ∈ gridState A B ↔ b ∈ B := by simp [gridState,Finset.mem_map]

/-- A bijection respecting the grid relation forces the retained terminal
count to be exactly the number of source slots. -/
theorem grid_state_card {m : ℕ} (T : Finset (GridTerminal m))
    (h : MatchingOn (relationGraph (@gridRelation m)) (relationActive (gridRightState T))) :
    T.card = 2*m := by
  obtain ⟨e,_⟩ := (relation_matching_iff _ _).mp h
  have hc := Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_coe,gridRightState_card] at hc
  omega

/-- A balanced exchange preserves the number of retained terminal labels. -/
theorem gridState_card_of_eq {m : ℕ} (A B : Finset (GridLabel m)) (h : A.card = B.card) :
    (gridState A B).card = 2*m := by
  have hd : Disjoint (Aᶜ.map (⟨Sum.inl,Sum.inl_injective⟩ : GridLabel m ↪ GridTerminal m))
      (B.map ⟨Sum.inr,Sum.inr_injective⟩) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hy
    cases hb
  rw [gridState,Finset.card_union_of_disjoint hd,Finset.card_map,Finset.card_map,Finset.card_compl]
  have hA := Finset.card_le_univ A
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hA ⊢
  omega

/-- Realize a set of distinct cells with distinct labels at both ends. -/
theorem grid_state_of_cells {m : ℕ} (C : Finset (GridCell m))
    (a b : C → GridLabel m) (ha : Function.Injective a) (hb : Function.Injective b)
    (hrow : ∀ c, (a c).1 = c.val.1) (hcol : ∀ c, (b c).1 = c.val.2) :
    MatchingOn (relationGraph (@gridRelation m))
      (relationActive (gridRightState (gridState (Finset.univ.image a) (Finset.univ.image b)))) := by
  classical
  let A := Finset.univ.image a
  let B := Finset.univ.image b
  let f : GridLeft m → GridRight m := fun l => match l with
    | .inl s => if h : ∃ c : C, a c = s then .inr (Classical.choose h).val else .inl (.inl s)
    | .inr c => if h : c ∈ C then .inl (.inr (b ⟨c,h⟩)) else .inr c
  have hfa (s : GridLabel m) (c : C) (h : a c = s) : f (.inl s) = .inr c.val := by
    have he : ∃ d : C, a d = s := ⟨c,h⟩
    have hc : Classical.choose he = c := ha ((Classical.choose_spec he).trans h.symm)
    simp only [f]
    rw [dif_pos he, hc]
  have hfb (s : GridLabel m) (h : ¬ ∃ c : C, a c = s) : f (.inl s) = .inl (.inl s) := by
    simp only [f]
    rw [dif_neg h]
  have hfc (c : C) : f (.inr c.val) = .inl (.inr (b c)) := by simp [f,c.prop]
  have hfd (c : GridCell m) (h : c ∉ C) : f (.inr c) = .inr c := by simp [f,h]
  have hA (s : GridLabel m) : s ∈ A ↔ ∃ c : C, a c = s := by simp [A,Finset.mem_image]
  have hB (s : GridLabel m) : s ∈ B ↔ ∃ c : C, b c = s := by simp [B,Finset.mem_image]
  have hmem (l : GridLeft m) : f l ∈ gridRightState (gridState A B) ∧ gridRelation l (f l) := by
    cases l with
    | inl s =>
      by_cases h : ∃ c : C, a c = s
      · obtain ⟨c,hc⟩ := h
        rw [hfa s c hc]
        exact ⟨gridRightState_inr _ _,hc ▸ hrow c⟩
      · rw [hfb s h]
        exact ⟨by simpa [hA] using h, rfl⟩
    | inr c =>
      by_cases h : c ∈ C
      · rw [hfc ⟨c,h⟩]
        exact ⟨by simp [hB],(hcol ⟨c,h⟩).symm⟩
      · rw [hfd c h]
        exact ⟨gridRightState_inr _ _,rfl⟩
  let g (l : GridLeft m) : gridRightState (gridState A B) := ⟨f l,(hmem l).1⟩
  have hsurj : Function.Surjective g := by
    intro v
    rcases hv : v.val with (s|t) | c
    · have hs : ¬ ∃ d : C, a d = s := by
        have hm := v.prop
        rw [hv] at hm
        simpa [hA] using hm
      exact ⟨.inl s,Subtype.ext ((hfb s hs).trans hv.symm)⟩
    · have ht : ∃ d : C, b d = t := by
        have hm := v.prop
        rw [hv] at hm
        simpa [hB] using hm
      obtain ⟨d,hd⟩ := ht
      refine ⟨.inr d.val,Subtype.ext ?_⟩
      rw [show (g (.inr d.val)).val = f (.inr d.val) from rfl,hfc d,hd,hv]
    · by_cases hc : c ∈ C
      · let d : C := ⟨c,hc⟩
        exact ⟨.inl (a d),Subtype.ext ((hfa (a d) d rfl).trans hv.symm)⟩
      · exact ⟨.inr c,Subtype.ext ((hfd c hc).trans hv.symm)⟩
  have hAB : A.card = B.card := by
    dsimp [A,B]
    rw [Finset.card_image_of_injective _ ha,Finset.card_image_of_injective _ hb]
  have hcard : Fintype.card (GridLeft m) = Fintype.card (gridRightState (gridState A B)) := by
    rw [Fintype.card_coe,gridRightState_card,gridState_card_of_eq A B hAB]
    simp [Nat.mul_comm]
  exact (relation_matching_iff _ _).mpr
    ⟨Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj,hcard⟩),
      fun l => (hmem l).2⟩

/-- A double exchange in one cell is impossible: both removed source slots
would have to use the same private cell vertex. -/
theorem grid_state_forbidden {m : ℕ} (a a' b b' : GridLabel m)
    (ha : a ≠ a') (hrow : a.1 = a'.1) (hcol : b.1 = b'.1) :
    ¬ MatchingOn (relationGraph (@gridRelation m))
      (relationActive (gridRightState (gridState {a,a'} {b,b'}))) := by
  classical
  intro h
  obtain ⟨e,he⟩ := (relation_matching_iff _ _).mp h
  have hcell (s : GridLabel m) (hs : s ∈ ({a,a'} : Finset (GridLabel m))) :
      ∃ c : GridCell m, (e (.inl s)).val = .inr c ∧ c.1 = s.1 ∧ c.2 = b.1 := by
    have hm := (e (.inl s)).prop
    have hr := he (.inl s)
    rcases hf : (e (.inl s)).val with (u|v) | c
    · rw [hf] at hm hr
      change s = u at hr
      subst u
      exact False.elim ((mem_gridState_source _ _ s).mp ((gridRightState_inl _ _).mp hm) hs)
    · rw [hf] at hr
      exact False.elim hr
    · rw [hf] at hr
      change s.1 = c.1 at hr
      have hn : (e (.inr c)).val ≠ .inr c := by
        intro hh
        have heq : e (.inl s) = e (.inr c) := Subtype.ext (hf.trans hh.symm)
        cases e.injective heq
      have hm' := (e (.inr c)).prop
      have hr' := he (.inr c)
      rcases hh : (e (.inr c)).val with (u|v) | d
      · rw [hh] at hr'; exact False.elim hr'
      · rw [hh] at hm' hr'
        change c.2 = v.1 at hr'
        have hv := (mem_gridState_sink _ _ v).mp ((gridRightState_inl _ _).mp hm')
        simp only [Finset.mem_insert,Finset.mem_singleton] at hv
        refine ⟨c,rfl,hr.symm,?_⟩
        rcases hv with rfl | rfl
        · exact hr'
        · exact hr'.trans hcol.symm
      · rw [hh] at hr'
        change c = d at hr'
        exact False.elim (hn (hh.trans (congrArg Sum.inr hr'.symm)))
  obtain ⟨c,hc,hr,hc'⟩ := hcell a (by simp)
  obtain ⟨d,hd,hr',hd'⟩ := hcell a' (by simp)
  have hcd : c = d := Prod.ext (hr.trans (hrow.trans hr'.symm)) (hc'.trans hd'.symm)
  have hval : (e (.inl a)).val = (e (.inl a')).val := by
    rw [hcd] at hc
    exact hc.trans hd.symm
  exact ha (Sum.inl.inj (e.injective (Subtype.ext hval)))

/-- The baseline state retains precisely the first group of terminal labels. -/
theorem grid_state_empty (m : ℕ) :
    MatchingOn (relationGraph (@gridRelation m))
      (relationActive (gridRightState (gridState ∅ ∅))) := by
  classical
  let C : Finset (GridCell m) := ∅
  let a : C → GridLabel m := fun c => False.elim (by simpa only [C, Finset.notMem_empty] using c.prop)
  have h := grid_state_of_cells C a a
    (fun c _ _ => False.elim (by simpa only [C, Finset.notMem_empty] using c.prop))
    (fun c _ _ => False.elim (by simpa only [C, Finset.notMem_empty] using c.prop))
    (fun c => False.elim (by simpa only [C, Finset.notMem_empty] using c.prop))
    (fun c => False.elim (by simpa only [C, Finset.notMem_empty] using c.prop))
  have hA : Finset.univ.image a = ∅ := by
    ext x
    constructor
    · intro hx
      obtain ⟨c,_,_⟩ := Finset.mem_image.mp hx
      exact False.elim (by simpa only [C, Finset.notMem_empty] using c.prop)
    · intro hx
      exact False.elim (by simpa using hx)
  simpa only [hA] using h

/-- Every single exchange between the two groups is feasible. -/
theorem grid_state_single {m : ℕ} (a b : GridLabel m) :
    MatchingOn (relationGraph (@gridRelation m))
      (relationActive (gridRightState (gridState {a} {b}))) := by
  classical
  let C : Finset (GridCell m) := {(a.1,b.1)}
  let c : C := ⟨(a.1,b.1),by simp [C]⟩
  have hc (d : C) : d = c := Subtype.ext (by simpa only [C, Finset.mem_singleton] using d.prop)
  let f : C → GridLabel m := fun _ => a
  let g : C → GridLabel m := fun _ => b
  have h := grid_state_of_cells C f g (fun x y _ => (hc x).trans (hc y).symm)
    (fun x y _ => (hc x).trans (hc y).symm)
    (fun d => by rw [hc d]) (fun d => by rw [hc d])
  have hf : Finset.univ.image f = {a} := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun ⟨_,hx⟩ => hx.symm,fun hx => ⟨c,hx.symm⟩⟩
  have hg : Finset.univ.image g = {b} := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun ⟨_,hx⟩ => hx.symm,fun hx => ⟨c,hx.symm⟩⟩
  simpa only [hf,hg] using h

/-- The rows and columns of a rectangle of width and height at most two
can all be served simultaneously, using its distinct private cells. -/
theorem grid_state_rectangle {m : ℕ} (i i' j j' : Fin m) :
    ∃ A B : Finset (GridLabel m), A.card = ({i,i'} : Finset (Fin m)).card *
        ({j,j'} : Finset (Fin m)).card ∧ B.card = A.card ∧
      (∀ a ∈ A, a.1 ∈ ({j,j'} : Finset (Fin m))) ∧
      (∀ b ∈ B, b.1 ∈ ({i,i'} : Finset (Fin m))) ∧
      MatchingOn (relationGraph (@gridRelation m))
        (relationActive (gridRightState (gridState A B))) := by
  classical
  let I : Finset (Fin m) := {i,i'}
  let J : Finset (Fin m) := {j,j'}
  let C := J.product I
  let a (c : C) : GridLabel m := (c.val.1,decide (c.val.2 ≠ i))
  let b (c : C) : GridLabel m := (c.val.2,decide (c.val.1 ≠ j))
  have ha : Function.Injective a := by
    intro c d h
    apply Subtype.ext
    apply Prod.ext
    · simpa only [a] using congrArg (Prod.fst : GridLabel m → Fin m) h
    · have hc : c.val.2 ∈ I := (Finset.mem_product.mp c.prop).2
      have hd : d.val.2 ∈ I := (Finset.mem_product.mp d.prop).2
      have he := congrArg Prod.snd h
      change decide (c.val.2 ≠ i) = decide (d.val.2 ≠ i) at he
      simp only [I,Finset.mem_insert,Finset.mem_singleton] at hc hd
      rcases hc with hc | hc <;> rcases hd with hd | hd <;> rw [hc,hd] at he ⊢ <;> simp_all
  have hb : Function.Injective b := by
    intro c d h
    apply Subtype.ext
    apply Prod.ext
    · have hc : c.val.1 ∈ J := (Finset.mem_product.mp c.prop).1
      have hd : d.val.1 ∈ J := (Finset.mem_product.mp d.prop).1
      have he := congrArg Prod.snd h
      change decide (c.val.1 ≠ j) = decide (d.val.1 ≠ j) at he
      simp only [J,Finset.mem_insert,Finset.mem_singleton] at hc hd
      rcases hc with hc | hc <;> rcases hd with hd | hd <;> rw [hc,hd] at he ⊢ <;> simp_all
    · simpa only [b] using congrArg (Prod.fst : GridLabel m → Fin m) h
  refine ⟨Finset.univ.image a,Finset.univ.image b,?_,?_,?_,?_,
    grid_state_of_cells C a b ha hb (fun _ => rfl) (fun _ => rfl)⟩
  · rw [Finset.card_image_of_injective _ ha,Finset.card_univ,Fintype.card_coe]
    dsimp only [C, I, J]
    rw [Nat.mul_comm]
    exact Finset.card_product _ _
  · rw [Finset.card_image_of_injective _ ha,Finset.card_image_of_injective _ hb]
  · intro x hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp c.prop).1
  · intro x hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp c.prop).2

abbrev GridInternal (m : ℕ) := GridLeft m ⊕ GridCell m

noncomputable def gridLabels (m : ℕ) : GridTerminal m ≃ Fin (4*m) :=
  Fintype.equivFinOfCardEq (by simp [GridTerminal,GridLabel] <;> omega)

/-- Relabel the explicit bipartite graph to the common MMN vertex type. -/
noncomputable def gridVertices (m : ℕ) :
    Vertex (4*m) (Fintype.card (GridInternal m)) ≃ GridLeft m ⊕ GridRight m where
  toFun
    | .inl t => .inr (.inl ((gridLabels m).symm t))
    | .inr u => match (Fintype.equivFin (GridInternal m)).symm u with
      | .inl l => .inl l
      | .inr c => .inr (.inr c)
  invFun
    | .inl l => .inr (Fintype.equivFin (GridInternal m) (.inl l))
    | .inr (.inl t) => .inl (gridLabels m t)
    | .inr (.inr c) => .inr (Fintype.equivFin (GridInternal m) (.inr c))
  left_inv := by
    rintro (t|u)
    · simp
    · rcases he : (Fintype.equivFin (GridInternal m)).symm u with l|c
      · simp only [he]; rw [← he,Equiv.apply_symm_apply]
      · simp only [he]; rw [← he,Equiv.apply_symm_apply]
  right_inv := by
    rintro (l|(t|c)) <;> simp

noncomputable def gridInput (m : ℕ) : SimpleGraph (Vertex (4*m) (Fintype.card (GridInternal m))) :=
  (relationGraph (@gridRelation m)).comap (gridVertices m)

/-- The paper's retained-terminal semantics, after relabeling. -/
theorem feasible_gridInput_iff {m : ℕ} (T : Finset (GridTerminal m)) :
    Feasible (gridInput m) (T.map (gridLabels m).toEmbedding) ↔
      MatchingOn (relationGraph (@gridRelation m)) (relationActive (gridRightState T)) := by
  classical
  rw [feasible_iff_matchingOn,gridInput]
  have h : retained (n := Fintype.card (GridInternal m)) (T.map (gridLabels m).toEmbedding) =
      gridVertices m ⁻¹' relationActive (gridRightState T) := by
    ext v
    rcases v with t|u
    · change (t ∈ T.map (gridLabels m).toEmbedding) ↔ (Sum.inl ((gridLabels m).symm t) : GridRight m) ∈ gridRightState T
      rw [gridRightState_inl]
      simp only [Finset.mem_map,Equiv.toEmbedding_apply]
      exact ⟨fun ⟨x,hx,he⟩ => by rwa [← he,Equiv.symm_apply_apply],
        fun hx => ⟨_,hx,(gridLabels m).apply_symm_apply t⟩⟩
    · change True ↔ (gridVertices m (.inr u)) ∈ relationActive (gridRightState T)
      rcases he : (Fintype.equivFin (GridInternal m)).symm u with l|c
      · simp [gridVertices,he,relationActive]
      · simp [gridVertices,he,relationActive]
  rw [h,matchingOn_comap_equiv]

end MMN
