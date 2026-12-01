/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.InitialState
import MMN.CandidateSearch

/-!
# Growth under a single edge addition

For a nonempty feasible-state family, the maximum feasible-state size increases
by at most two, allowing exact bounded
comparisons during saturation.
-/

open scoped symmDiff

namespace MMN

section OddBlocks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adding an even number of independent twins of a vertex outside a Tutte
    separator cannot remove its obstruction. If the old vertex belongs to
    an odd block, enlarge that block; otherwise leave all odd blocks alone. -/
theorem OddBarrier.no_matching_add_even_twins {G : SimpleGraph V} {S : Set V}
    (C : OddBarrier G S) (v : V) (hv : v ∈ S) (hvB : v ∉ C.B)
    (E : Finset V) (hE : ∀ x ∈ E, x ∉ S) (heven : Even E.card)
    (htwin : ∀ x ∈ E, ∀ y ∈ S, G.Adj x y ↔ G.Adj v y)
    (hind : ∀ x ∈ E, ∀ y ∈ E, ¬ G.Adj x y) :
    ¬ MatchingOn G (S ∪ (E : Set V)) := by
  let D (c : Fin C.m) := if v ∈ C.D c then C.D c ∪ E else C.D c
  have hd (c : Fin C.m) (x : V) : x ∈ D c ↔ x ∈ C.D c ∨ (v ∈ C.D c ∧ x ∈ E) := by
    by_cases h : v ∈ C.D c <;> simp [D,h]
  have hdis (c : Fin C.m) : Disjoint (C.D c) E := by
    apply Finset.disjoint_left.mpr
    exact fun x hx he => hE x he (C.Dsub c hx)
  have hbar : Nonempty (OddBarrier G (S ∪ (E : Set V))) := by
    refine ⟨⟨C.B,C.m,D,fun x hx => Or.inl (C.Bsub hx),?_,?_,?_,?_,?_,C.defect⟩⟩
    · intro c x hx
      rcases (hd c x).mp hx with h | ⟨_,h⟩
      · exact Or.inl (C.Dsub c h)
      · exact Or.inr h
    · intro c x hx hb
      rcases (hd c x).mp hx with h | ⟨_,h⟩
      · exact C.Dout c x h hb
      · exact hE x h (C.Bsub hb)
    · intro c d hcd
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rcases (hd c x).mp hx with hc | ⟨hc,hx⟩ <;>
        rcases (hd d x).mp hy with hdd | ⟨hdd,hy⟩
      · exact Finset.disjoint_left.mp (C.Ddis c d hcd) hc hdd
      · exact hE x hy (C.Dsub c hc)
      · exact hE x hx (C.Dsub d hdd)
      · exact Finset.disjoint_left.mp (C.Ddis c d hcd) hc hdd
    · intro c
      by_cases hc : v ∈ C.D c
      · simp only [D,if_pos hc,Finset.card_union_of_disjoint (hdis c)]
        obtain ⟨a,ha⟩ := C.Dodd c
        obtain ⟨b,hb⟩ := heven
        exact ⟨a+b,by omega⟩
      · simpa [D,hc] using C.Dodd c
    · intro c x hx y hy hxy hyB
      apply (hd c y).mpr
      rcases (hd c x).mp hx with hx | ⟨hvD,hx⟩ <;> rcases hy with hy | hy
      · exact Or.inl (C.Dclosed c x hx y hy hxy hyB)
      · have hxv : G.Adj x v := ((htwin y hy x (C.Dsub c hx)).mp hxy.symm).symm
        exact Or.inr ⟨C.Dclosed c x hx v hv hxv hvB,hy⟩
      · exact Or.inl (C.Dclosed c v hvD y hy ((htwin x hx y hy).mp hxy) hyB)
      · exact False.elim (hind x hx y hy hxy)
  obtain ⟨B⟩ := hbar
  exact B.no_matching

/-- If all removed vertices belong to the old separator, its odd blocks
    remain closed. A single extra edge can be paid for by its two endpoints. -/
theorem OddBarrier.no_matching_remove_separator_add_edge {G H : SimpleGraph V} {S : Set V}
    (C : OddBarrier G S) (E : Finset V) (hE : E ⊆ C.B) (hsize : 2 ≤ E.card)
    (a b : V) (hle : H ≤ G ⊔ SimpleGraph.edge a b) :
    ¬ MatchingOn H (S \ (E : Set V)) := by
  intro hm
  let B := insert a (insert b (C.B \ E))
  have hB : B.card ≤ C.B.card := by
    have h₁ : B.card ≤ (insert b (C.B \ E)).card + 1 := Finset.card_insert_le _ _
    have h₂ : (insert b (C.B \ E)).card ≤ (C.B \ E).card + 1 := Finset.card_insert_le _ _
    have hc := Finset.card_sdiff_of_subset hE
    have he := Finset.card_le_card hE
    omega
  have hclosed : ∀ c : Fin C.m, ∀ x ∈ C.D c, ∀ y ∈ S \ (E : Set V),
      H.Adj x y → y ∉ B → y ∈ C.D c := by
    intro c x hx y hy hadj hyB
    have hyB' : y ∉ C.B := by
      intro hyC
      apply hyB
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hyC,hy.2⟩))
    rcases (SimpleGraph.sup_adj ..).mp (hle hadj) with hg | he
    · exact C.Dclosed c x hx y hy.1 hg hyB'
    · rcases ((SimpleGraph.edge_adj ..).mp he).1 with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
        exact False.elim (hyB (by simp [B]))
  have h := odd_blocks_card_le H (S \ (E : Set V)) B (Finset.univ : Finset (Fin C.m)) C.D
    (fun c _ x hx => ⟨C.Dsub c hx,fun he => C.Dout c x hx (hE he)⟩)
    (fun c _ d _ hcd => C.Ddis c d hcd) (fun c _ => C.Dodd c)
    (fun c _ => hclosed c) hm
  have hh : C.m ≤ B.card := by simpa using h
  have hdef := C.defect
  omega

end OddBlocks

section Padding

variable {k n q : ℕ}

/-- Keep all original vertices and only the listed auxiliary vertices. -/
def paddingActive (A : Finset (Fin q)) : Set (PaddingVertex k n q) :=
  {v | match v with
    | .inl _ => True
    | .inr d => d ∈ A}

private def auxEmbedding : Fin q ↪ PaddingVertex k n q := ⟨Sum.inr,Sum.inr_injective⟩

private def paddingSubsetEmbedding (A : Finset (Fin q)) :
    PaddingVertex k n A.card ↪ PaddingVertex k n q where
  toFun
    | .inl v => .inl v
    | .inr d => .inr (A.orderIsoOfFin rfl d).val
  inj' := by
    rintro (x | d) (y | e) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · exact congrArg Sum.inr ((A.orderIsoOfFin rfl).injective (Subtype.ext (Sum.inr.inj h)))

private theorem paddingSubsetEmbedding_range (A : Finset (Fin q)) :
    Set.range (paddingSubsetEmbedding (k := k) (n := n) A) = paddingActive A := by
  ext x
  rcases x with x | a
  · exact ⟨fun _ => trivial,fun _ => ⟨.inl x,rfl⟩⟩
  · constructor
    · rintro ⟨x,hx⟩
      rcases x with x | d
      · cases hx
      · exact Sum.inr.inj hx ▸ (A.orderIsoOfFin rfl d).property
    · intro ha
      let d := (A.orderIsoOfFin rfl).symm ⟨a,ha⟩
      exact ⟨.inr d,congrArg Sum.inr (congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply ⟨a,ha⟩))⟩

/-- The exact-size padding equivalence also holds in a common ambient graph. -/
theorem paddingActive_matching_iff (G : SimpleGraph (Vertex k n)) (A : Finset (Fin q)) :
    MatchingOn (terminalPadding G q) (paddingActive A) ↔
      ∃ X : Finset (Fin k), Feasible G X ∧ X.card + A.card = k := by
  let e := paddingSubsetEmbedding (k := k) (n := n) A
  have hr : Set.range e = paddingActive A := paddingSubsetEmbedding_range A
  have hp : e ⁻¹' paddingActive A = Set.univ := by
    rw [← hr]
    ext v
    exact ⟨fun _ => trivial,fun _ => ⟨v,rfl⟩⟩
  have hg : (terminalPadding G q).comap e = terminalPadding G A.card := by
    ext x y
    rcases x with x | d <;> rcases y with y | b
    · rfl
    · cases x <;> rfl
    · cases y <;> rfl
    · rfl
  have h := matchingOn_comap_embedding e (terminalPadding G q) (paddingActive A) (by rw [hr])
  rw [hp,hg] at h
  exact h.symm.trans (terminalPadding_matching_iff G A.card)

private theorem paddingActive_union (A E : Finset (Fin q)) :
    paddingActive (k := k) (n := n) (A ∪ E) =
      paddingActive A ∪
        ((E.map auxEmbedding : Finset (PaddingVertex k n q)) : Set (PaddingVertex k n q)) := by
  ext v
  cases v with
  | inl x => simp [paddingActive]
  | inr a => simp [paddingActive,auxEmbedding]

private theorem paddingActive_sdiff (A E : Finset (Fin q)) :
    paddingActive (k := k) (n := n) (A \ E) =
      paddingActive A \
        ((E.map auxEmbedding : Finset (PaddingVertex k n q)) : Set (PaddingVertex k n q)) := by
  ext v
  cases v with
  | inl x => simp [paddingActive,auxEmbedding]
  | inr a => simp [paddingActive,auxEmbedding]

/-- Any positive-defect barrier for the smaller active auxiliary set contains
    all its auxiliary vertices if adjoining an even number yields a matching. -/
theorem paddingBarrier_contains_aux (G : SimpleGraph (Vertex k n))
    (A E : Finset (Fin q)) (hdis : Disjoint A E) (heven : Even E.card)
    (C : OddBarrier (terminalPadding G q) (paddingActive A))
    (hm : MatchingOn (terminalPadding G q) (paddingActive (A ∪ E))) :
    A.map auxEmbedding ⊆ C.B := by
  intro v hv
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hv
  by_contra hnot
  have hnew : ∀ x ∈ E.map (auxEmbedding (k := k) (n := n)), x ∉ paddingActive A := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    exact fun hn => Finset.disjoint_left.mp hdis hn ha
  have he : Even (E.map (auxEmbedding (k := k) (n := n))).card := by simpa using heven
  have htw : ∀ x ∈ E.map (auxEmbedding (k := k) (n := n)), ∀ y ∈ paddingActive A,
      (terminalPadding G q).Adj x y ↔ (terminalPadding G q).Adj (.inr d) y := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    cases y with
    | inl y => cases y <;> rfl
    | inr b => rfl
  have hind : ∀ x ∈ E.map (auxEmbedding (k := k) (n := n)),
      ∀ y ∈ E.map (auxEmbedding (k := k) (n := n)), ¬ (terminalPadding G q).Adj x y := by
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
    exact id
  exact C.no_matching_add_even_twins (.inr d) hd hnot _ hnew he htw hind
    ((paddingActive_union A E) ▸ hm)

/-- Removing two auxiliary terminals from a maximum-state padding yields
an infeasible active set; restoring those two vertices is feasible. -/
theorem exists_padding_split (G : SimpleGraph (Vertex k n)) (Y : Finset (Fin k))
    (hY : Feasible G Y) (hmax : ∀ X, Feasible G X → X.card ≤ Y.card)
    (hq : 2 ≤ k-Y.card) :
    ∃ A E : Finset (Fin (k-Y.card)), A.card = k-Y.card-2 ∧ E.card = 2 ∧
      Disjoint A E ∧ MatchingOn (terminalPadding G (k-Y.card)) (paddingActive (A ∪ E)) ∧
      ¬ MatchingOn (terminalPadding G (k-Y.card)) (paddingActive A) := by
  classical
  let q := k-Y.card
  have hYk : Y.card ≤ k := by simpa using Finset.card_le_univ Y
  change 2 ≤ q at hq
  let U : Finset (Fin q) := Finset.univ
  have hU : U.card = q := by simp [U]
  obtain ⟨A,hAU,hA⟩ := Finset.exists_subset_card_eq (s := U) (n := q-2) (by omega)
  let E := U \ A
  have hE : E.card = 2 := by
    show (U \ A).card = 2
    rw [Finset.card_sdiff_of_subset hAU,hU,hA]
    dsimp [q]
    omega
  have hdis : Disjoint A E := by
    apply Finset.disjoint_left.mpr
    intro a ha he
    exact (Finset.mem_sdiff.mp he).2 ha
  have hunion : A ∪ E = U := by
    ext a
    simp only [E,Finset.mem_union,Finset.mem_sdiff]
    exact ⟨fun h => h.elim (fun ha => hAU ha) And.left,fun h => by by_cases ha : a ∈ A <;> simp [ha,h]⟩
  have hmU : MatchingOn (terminalPadding G q) (paddingActive U) :=
    (paddingActive_matching_iff G U).mpr ⟨Y,hY,by rw [hU]; dsimp [q]; omega⟩
  have hmAE : MatchingOn (terminalPadding G q) (paddingActive (A ∪ E)) := hunion.symm ▸ hmU
  have hnA : ¬ MatchingOn (terminalPadding G q) (paddingActive A) := by
    intro h
    obtain ⟨Z,hZ,hcard⟩ := (paddingActive_matching_iff G A).mp h
    have hle := hmax Z hZ
    rw [hA] at hcard
    dsimp [q] at hcard
    omega
  exact ⟨A,E,hA,hE,hdis,hmAE,hnA⟩

theorem padding_even_of_feasible (G : SimpleGraph (Vertex k n))
    (X : Finset (Fin k)) (hX : Feasible G X) : Even (k+n+(k-X.card)) := by
  have hc : X.card ≤ k := by simpa using Finset.card_le_univ X
  obtain ⟨f,hf,ha⟩ := terminalPadding_matching_of_feasible (q := k-X.card) G X hX (by omega)
  obtain ⟨M,hM⟩ := (hasPerfectMatching_iff_involution (terminalPadding G (k-X.card))).mpr
    ⟨f,hf,fun v => (ha v trivial).1⟩
  simpa [PaddingVertex,Vertex] using hM.even_card

private theorem padding_le_sup_edge {G H : SimpleGraph (Vertex k n)} (a b : Vertex k n)
    (hle : H ≤ G ⊔ SimpleGraph.edge a b) :
    terminalPadding H q ≤ terminalPadding G q ⊔ SimpleGraph.edge (.inl a) (.inl b) := by
  rintro (x | d) (y | e) h
  · rcases (SimpleGraph.sup_adj ..).mp (hle h) with hg | he
    · exact (SimpleGraph.sup_adj ..).mpr (Or.inl hg)
    · apply (SimpleGraph.sup_adj ..).mpr
      right
      rw [SimpleGraph.edge_adj] at he ⊢
      rcases he with ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,hne⟩
      · exact ⟨Or.inl ⟨rfl,rfl⟩,fun h => hne (Sum.inl.inj h)⟩
      · exact ⟨Or.inr ⟨rfl,rfl⟩,fun h => hne (Sum.inl.inj h)⟩
  · cases x <;> exact (SimpleGraph.sup_adj ..).mpr (Or.inl h)
  · cases y <;> exact (SimpleGraph.sup_adj ..).mpr (Or.inl h)
  · exact False.elim h

/-- For a nonempty feasible-state family, adding one edge increases the maximum
    size of a feasible state by at most two. The
    proof uses Tutte barriers in terminal-padded graphs. -/
theorem feasible_card_le_of_one_edge {G H : SimpleGraph (Vertex k n)}
    (a b : Vertex k n) (hle : H ≤ G ⊔ SimpleGraph.edge a b)
    (Y X : Finset (Fin k)) (hY : Feasible G Y)
    (hmax : ∀ Z, Feasible G Z → Z.card ≤ Y.card) (hX : Feasible H X) :
    X.card ≤ Y.card + 2 := by
  classical
  by_contra! hbad
  have hXk : X.card ≤ k := by simpa using Finset.card_le_univ X
  have hYk : Y.card ≤ k := by simpa using Finset.card_le_univ Y
  obtain ⟨u,hu⟩ := padding_even_of_feasible G Y hY
  obtain ⟨v,hv⟩ := padding_even_of_feasible H X hX
  have hgap : Y.card + 4 ≤ X.card := by omega
  let q := k-Y.card
  have hq : 4 ≤ q := by dsimp [q]; omega
  obtain ⟨A,E,hA,hE,hdis,hmAE,hnA⟩ := exists_padding_split G Y hY hmax (by change 4 ≤ k-Y.card at hq; omega)
  obtain ⟨C⟩ := exists_oddBarrier_of_no_matching (terminalPadding G q) (paddingActive A) hnA
  have hall := paddingBarrier_contains_aux G A E hdis (by rw [hE]; decide) C hmAE
  obtain ⟨D,hDA,hD⟩ := Finset.exists_subset_card_eq (s := A) (n := k-X.card) (by rw [hA]; omega)
  let F := A \ D
  have hF : 2 ≤ F.card := by
    show 2 ≤ (A \ D).card
    rw [Finset.card_sdiff_of_subset hDA,hA,hD]
    omega
  have hFB : F.map (auxEmbedding (k := k) (n := n)) ⊆ C.B := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hx
    exact hall (Finset.mem_map.mpr ⟨d,(Finset.mem_sdiff.mp hd).1,rfl⟩)
  have hAD : A \ F = D := by
    ext d
    simp only [F,Finset.mem_sdiff]
    exact ⟨fun h => by by_contra hn; exact h.2 ⟨h.1,hn⟩,
      fun h => ⟨hDA h,fun hf => hf.2 h⟩⟩
  have hmD : MatchingOn (terminalPadding H q) (paddingActive D) :=
    (paddingActive_matching_iff H D).mpr ⟨X,hX,by rw [hD]; omega⟩
  have hm' : MatchingOn (terminalPadding H q)
      (paddingActive A \
        ((F.map auxEmbedding : Finset (PaddingVertex k n q)) : Set (PaddingVertex k n q))) := by
    rw [← paddingActive_sdiff,hAD]
    exact hmD
  exact C.no_matching_remove_separator_add_edge (F.map auxEmbedding) hFB (by simpa using hF)
    (.inl a) (.inl b) (padding_le_sup_edge a b hle) hm'

end Padding

variable {k n : ℕ}

/-- Translating by Y transports the single-edge growth bound to the cap
    on |X △ Y|. The proof obtains a maximum state in the translated graph
    using `findInitialState_spec`. -/
theorem stateCap_addEdge (oracle : MatchingOracleFamily k) (hok : MatchingOracleFamilyCorrect oracle)
    (G : EdgeListGraph k n) (Y : Finset (Fin k)) (r : ℕ)
    (hne : ∃ X, Feasible G.toGraph X) (hcap : StateCap G Y r)
    (e : EdgeListGraph.Edge k n) : StateCap (G.addEdge e) Y (r+2) := by
  let K := flipEdgeListSet G Y
  let H := flipEdgeListSet (G.addEdge e) Y
  have hspec := findInitialState_spec oracle hok K
  have hnonempty : ∃ Z, Feasible K.toGraph Z := by
    obtain ⟨X,hX⟩ := hne
    refine ⟨X ∆ Y,?_⟩
    change Feasible (flipEdgeListSet G Y).toGraph (X ∆ Y)
    rw [feasible_flipEdgeListSet,symmDiff_symmDiff_cancel_right]
    exact hX
  cases hR : (findInitialState oracle K).state with
  | none =>
    rw [hR] at hspec
    obtain ⟨Z,hZ⟩ := hnonempty
    exact False.elim (hspec Z hZ)
  | some U =>
    rw [hR] at hspec
    have hUr : U.card ≤ r := hcap U ((feasible_flipEdgeListSet G Y U).mp hspec.1)
    have hle : (G.addEdge e).toGraph ≤ G.toGraph ⊔ SimpleGraph.edge e.1 e.2 := by
      exact le_of_eq (EdgeListGraph.toGraph_addEdge G e)
    obtain ⟨a,b,hab⟩ := flipEdgeListSet_le_sup_edge G (G.addEdge e) e.1 e.2 hle Y
    intro Z hZ
    have hz : Feasible H.toGraph Z := (feasible_flipEdgeListSet (G.addEdge e) Y Z).mpr hZ
    have hg := feasible_card_le_of_one_edge a b hab U Z hspec.1 hspec.2 hz
    omega

/-- The state-growth bound makes bounded comparison exact during single-edge saturation in
    either coordinate system. -/
theorem edgeComparisonComplete_of_stateCap (oracle : MatchingOracleFamily k)
    (hok : MatchingOracleFamilyCorrect oracle) (base : EdgeListGraph k n)
    (Y : Finset (Fin k)) (r : ℕ) (hne : ∃ X, Feasible base.toGraph X)
    (hcap : StateCap base Y r) :
    EdgeComparisonComplete (stateOracleOf (oracle n)) base Y (min k (r+2)) := by
  intro G hG e Z hZ
  have hZk : Z.card ≤ k := by simpa using Finset.card_le_univ Z
  have hlarge : r+2 < Z.card := by omega
  have hne' : ∃ X, Feasible G.toGraph X := by
    obtain ⟨X,hX⟩ := hne
    exact ⟨X,(hG X).mp hX⟩
  have hcap' := hcap.ofEquivalent hG
  have hcap'' := stateCap_addEdge oracle hok G Y r hne' hcap' e
  have hbad : ¬ Feasible G.toGraph (Z ∆ Y) := fun h => by
    have hh := hcap' Z h
    omega
  have hbad' : ¬ Feasible (G.addEdge e).toGraph (Z ∆ Y) := fun h => by
    have hh := hcap'' Z h
    omega
  have hc := stateOracleOf_correct (oracle n) (hok n)
  cases h₁ : stateOracleOf (oracle n) G (Z ∆ Y) <;>
    cases h₂ : stateOracleOf (oracle n) (G.addEdge e) (Z ∆ Y)
  · rfl
  · exact False.elim (hbad' ((hc _ _).mp h₂))
  · exact False.elim (hbad ((hc _ _).mp h₁))
  · rfl

/-- Parameter-sensitive saturation with the cutoff supplied by the state-growth bound. -/
theorem saturateGraph_spec_bounded (oracle : MatchingOracleFamily k)
    (hok : MatchingOracleFamilyCorrect oracle) (G : EdgeListGraph k n)
    (Y : Finset (Fin k)) (r : ℕ) (hne : ∃ X, Feasible G.toGraph X)
    (hcap : StateCap G Y r) :
    SaturationSpec G (EdgeListGraph.edgeCandidates k n)
      (saturateGraph (stateOracleOf (oracle n)) Y (min k (r+2)) G) :=
  saturateGraph_spec (stateOracleOf (oracle n)) (stateOracleOf_correct (oracle n) (hok n))
    Y (min k (r+2)) G (edgeComparisonComplete_of_stateCap oracle hok G Y r hne hcap)

end MMN
