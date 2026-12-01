/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Terminal normalization

Flipping a terminal translates the feasible-state family by symmetric difference. A
feasible state can therefore be moved to the empty state.
-/

open scoped symmDiff

namespace MMN

variable {V W : Type*}

/-- A simple graph has a spanning perfect matching. -/
def HasPerfectMatching (G : SimpleGraph V) : Prop :=
  ∃ M : G.Subgraph, M.IsPerfectMatching

/-- A perfect matching represented by its partner function. -/
theorem hasPerfectMatching_iff_involution (G : SimpleGraph V) :
    HasPerfectMatching G ↔
      ∃ f : V → V, Function.Involutive f ∧ ∀ v, G.Adj v (f v) := by
  constructor
  · rintro ⟨M, hM⟩
    have h := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
    let f : V → V := fun v => Classical.choose (h v)
    have hf (v : V) : M.Adj v (f v) := (Classical.choose_spec (h v)).1
    refine ⟨f, fun v => ?_, fun v => M.adj_sub (hf v)⟩
    exact ((Classical.choose_spec (h (f v))).2 v (M.adj_symm (hf v))).symm
  · rintro ⟨f, hff, hf⟩
    let M : G.Subgraph := {
      verts := Set.univ
      Adj := fun v w => f v = w
      adj_sub := by
        intro v w h
        rw [← h]
        exact hf v
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨by
        intro v w h
        rw [← h]
        exact hff v⟩ }
    refine ⟨M, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr (fun v => ?_)⟩
    exact ⟨f v, rfl, fun _ (h : f v = _) => h.symm⟩

/-- A matching on a vertex set, with its partner function extended to the ambient type. -/
def MatchingOn (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ f : V → V, Function.Involutive f ∧ ∀ v ∈ S, G.Adj v (f v) ∧ f v ∈ S

theorem matchingOn_iff_exists_perfectMatching (G : SimpleGraph V) (S : Set V) :
    MatchingOn G S ↔ HasPerfectMatching (G.induce S) := by
  classical
  rw [hasPerfectMatching_iff_involution]
  constructor
  · rintro ⟨f, hff, hf⟩
    exact ⟨fun v => ⟨f v, (hf v v.property).2⟩,
      fun v => Subtype.ext (hff v), fun v => (hf v v.property).1⟩
  · rintro ⟨f, hff, hf⟩
    let g (v : V) : V := if hv : v ∈ S then f ⟨v, hv⟩ else v
    have hg (v : V) (hv : v ∈ S) : g v = (f ⟨v, hv⟩).val := by simp [g, hv]
    refine ⟨g, fun v => ?_, fun v hv => ?_⟩
    · by_cases hv : v ∈ S
      · rw [hg v hv, hg _ (f ⟨v, hv⟩).property]
        exact congrArg Subtype.val (hff ⟨v, hv⟩)
      · have he : g v = v := by simp [g, hv]
        rw [he, he]
    · rw [hg v hv]
      exact ⟨hf ⟨v, hv⟩, (f ⟨v, hv⟩).property⟩

theorem feasible_iff_matchingOn {k n : ℕ} (G : SimpleGraph (Vertex k n))
    (X : Finset (Fin k)) : Feasible G X ↔ MatchingOn G (retained X) :=
  (matchingOn_iff_exists_perfectMatching G (retained X)).symm

/-- It suffices to give partners and verify the matching identities on the retained set. -/
theorem matchingOn_of_localInvolution {G : SimpleGraph V} {S : Set V} (f : V → V)
    (hff : ∀ v ∈ S, f (f v) = v) (hf : ∀ v ∈ S, G.Adj v (f v) ∧ f v ∈ S) :
    MatchingOn G S := by
  classical
  let g (v : V) := if v ∈ S then f v else v
  have hg (v : V) (hv : v ∈ S) : g v = f v := by simp [g, hv]
  refine ⟨g, fun v => ?_, fun v hv => by rw [hg v hv]; exact hf v hv⟩
  by_cases hv : v ∈ S
  · rw [hg v hv, hg _ (hf v hv).2, hff v hv]
  · have he : g v = v := by simp [g, hv]
    rw [he, he]

theorem matchingOn_comap_equiv (e : V ≃ W) (G : SimpleGraph W) (S : Set W) :
    MatchingOn (G.comap e) (e ⁻¹' S) ↔ MatchingOn G S := by
  constructor
  · rintro ⟨f, hff, hf⟩
    refine ⟨fun v => e (f (e.symm v)), ?_, ?_⟩
    · intro v
      change e (f (e.symm (e (f (e.symm v))))) = v
      rw [e.symm_apply_apply, hff, e.apply_symm_apply]
    · intro v hv
      have h := hf (e.symm v) (show e (e.symm v) ∈ S by simpa using hv)
      exact ⟨by simpa using h.1, h.2⟩
  · rintro ⟨f, hff, hf⟩
    refine ⟨fun v => e.symm (f (e v)), ?_, ?_⟩
    · intro v
      change e.symm (f (e (e.symm (f (e v))))) = v
      rw [e.apply_symm_apply, hff, e.symm_apply_apply]
    · intro v hv
      have h := hf (e v) hv
      exact ⟨by simpa using h.1, by simpa using h.2⟩

private def addLeaf (G : SimpleGraph V) (a : V) : SimpleGraph (Option V) where
  Adj
    | some v, some w => G.Adj v w
    | none, some w => w = a
    | some v, none => v = a
    | none, none => False
  symm := ⟨fun v w h => by
    cases v <;> cases w
    · exact h
    · exact h
    · exact h
    · exact G.adj_symm h⟩
  loopless := ⟨fun v h => by
    cases v with
    | none => exact h
    | some v => exact G.irrefl h⟩

private def withLeaf (S : Set V) (a : V) (b : Prop) : Set (Option V) :=
  {v | match v with
    | none => b
    | some v => v ∈ S ∨ (b ∧ v = a)}

private theorem addLeaf_matchingOn (G : SimpleGraph V) (S : Set V) (a : V)
    (b : Prop) (ha : b → a ∉ S) :
    MatchingOn (addLeaf G a) (withLeaf S a b) ↔ MatchingOn G S := by
  classical
  constructor
  · rintro ⟨f, hff, hf⟩
    have hn (hb : b) : f none = some a := by
      have h := (hf none hb).1
      cases hmate : f none with
      | none =>
        rw [hmate] at h
        exact False.elim h
      | some w =>
        rw [hmate] at h
        exact congrArg some h
    let g (v : V) := (f (some v)).getD a
    have hmate (v : V) (hv : v ∈ S) :
        f (some v) = some (g v) ∧ g v ∈ S ∧ G.Adj v (g v) := by
      have h := hf (some v) (Or.inl hv)
      cases hfv : f (some v) with
      | none =>
        rw [hfv] at h
        have hfa := hff (some v)
        rw [hfv, hn h.2] at hfa
        exact False.elim (ha h.2 (Option.some.inj hfa ▸ hv))
      | some w =>
        rw [hfv] at h
        have hg : g v = w := by simp [g, hfv]
        refine ⟨by rw [hg], ?_, by rw [hg]; exact h.1⟩
        rw [hg]
        rcases h.2 with hw | ⟨hb, rfl⟩
        · exact hw
        · have he := hff none
          rw [hn hb] at he
          have hfv' := hff (some v)
          rw [hfv, he] at hfv'
          cases hfv'
    refine matchingOn_of_localInvolution g (fun v hv => ?_) (fun v hv => ?_)
    · have h := hff (some v)
      rw [(hmate v hv).1, (hmate (g v) (hmate v hv).2.1).1] at h
      exact Option.some.inj h
    · exact ⟨(hmate v hv).2.2, (hmate v hv).2.1⟩
  · rintro ⟨f, hff, hf⟩
    let g : Option V → Option V
      | none => some a
      | some v => if b ∧ v = a then none else some (f v)
    have hg (v : V) (hv : v ∈ S) : g (some v) = some (f v) := by
      have h : ¬ (b ∧ v = a) := by
        rintro ⟨hb, rfl⟩
        exact ha hb hv
      simp [g, h]
    have hga (hb : b) : g (some a) = none := by simp [g, hb]
    refine matchingOn_of_localInvolution g (fun v hv => ?_) (fun v hv => ?_)
    · cases v with
      | none =>
        change g (some a) = none
        exact hga hv
      | some v =>
        rcases hv with hv | ⟨hb, rfl⟩
        · rw [hg v hv, hg _ (hf v hv).2, hff v]
        · rw [hga hb]
    · cases v with
      | none =>
        exact ⟨rfl, Or.inr ⟨hv, rfl⟩⟩
      | some v =>
        rcases hv with hv | ⟨hb, rfl⟩
        · rw [hg v hv]
          exact ⟨(hf v hv).1, Or.inl (hf v hv).2⟩
        · rw [hga hb]
          exact ⟨rfl, hb⟩

private def optionSumRight (A B : Type*) : A ⊕ Option B ≃ Option (A ⊕ B) where
  toFun
    | Sum.inl a => some (Sum.inl a)
    | Sum.inr none => none
    | Sum.inr (some b) => some (Sum.inr b)
  invFun
    | none => Sum.inr none
    | some (Sum.inl a) => Sum.inl a
    | some (Sum.inr b) => Sum.inr (some b)
  left_inv := by rintro (a | (_ | b)) <;> rfl
  right_inv := by rintro (_ | (a | b)) <;> rfl

def leafRelabel {k n : ℕ} (t : Fin k) : Vertex k (n + 1) ≃ Option (Vertex k n) :=
  (Equiv.swap (Sum.inl t) (Sum.inr (0 : Fin (n + 1)))).trans
    ((Equiv.sumCongr (Equiv.refl _) (finSuccEquiv n)).trans
      (optionSumRight (Fin k) (Fin n)))

private theorem leafRelabel_inl_self {k n : ℕ} (t : Fin k) :
    leafRelabel (n := n) t (Sum.inl t) = none := by
  simp [leafRelabel, optionSumRight]

private theorem leafRelabel_inl_other {k n : ℕ} {t s : Fin k} (hs : s ≠ t) :
    leafRelabel (n := n) t (Sum.inl s) = some (Sum.inl s) := by
  have hswap : Equiv.swap (Sum.inl t) (Sum.inr (0 : Fin (n + 1))) (Sum.inl s) =
      Sum.inl s := Equiv.swap_apply_of_ne_of_ne (by simp [hs]) (by simp)
  simp [leafRelabel, hswap, optionSumRight]

private theorem leafRelabel_inr_zero {k n : ℕ} (t : Fin k) :
    leafRelabel (n := n) t (Sum.inr 0) = some (Sum.inl t) := by
  simp [leafRelabel, optionSumRight]

private theorem leafRelabel_inr_succ {k n : ℕ} (t : Fin k) (i : Fin n) :
    leafRelabel t (Sum.inr i.succ) = some (Sum.inr i) := by
  have hswap : Equiv.swap (Sum.inl t) (Sum.inr 0) (Sum.inr i.succ) = Sum.inr i.succ :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  simp [leafRelabel, hswap, optionSumRight]

private theorem leafRelabel_retained {k n : ℕ} (t : Fin k) (X : Finset (Fin k)) :
    leafRelabel (n := n) t ⁻¹' withLeaf (retained (X ∆ {t})) (Sum.inl t) (t ∈ X) =
      retained X := by
  ext v
  change leafRelabel t v ∈ withLeaf (retained (X ∆ {t})) (Sum.inl t) (t ∈ X) ↔
    v ∈ retained X
  rcases v with s | i
  · by_cases hs : s = t
    · subst s
      rw [leafRelabel_inl_self]
      rfl
    · rw [leafRelabel_inl_other hs]
      change (s ∈ X ∆ {t} ∨ t ∈ X ∧ Sum.inl s = (Sum.inl t : Vertex k n)) ↔ s ∈ X
      simp [Finset.mem_symmDiff, hs]
  · refine Fin.cases ?_ (fun j => ?_) i
    · rw [leafRelabel_inr_zero]
      change (t ∈ X ∆ {t} ∨ t ∈ X ∧ Sum.inl t = (Sum.inl t : Vertex k n)) ↔ True
      by_cases ht : t ∈ X <;> simp [Finset.mem_symmDiff, ht]
    · rw [leafRelabel_inr_succ]
      exact ⟨fun _ => trivial, fun _ => Or.inl trivial⟩

/-- Flipping one terminal adds a new leaf and makes the old terminal internal. -/
def flipTerminal {k n : ℕ} (G : SimpleGraph (Vertex k n)) (t : Fin k) :
    SimpleGraph (Vertex k (n + 1)) :=
  (addLeaf G (Sum.inl t)).comap (leafRelabel t)

/-- The adjacency relation of a terminal flip in its leaf coordinates. -/
theorem flipTerminal_adj_cases {k n : ℕ} (G : SimpleGraph (Vertex k n))
    (t : Fin k) (x y : Vertex k (n + 1)) :
    (flipTerminal G t).Adj x y ↔
      (match leafRelabel t x, leafRelabel t y with
      | some a, some b => G.Adj a b
      | none, some b => b = .inl t
      | some a, none => a = .inl t
      | none, none => False) := by
  rw [flipTerminal, SimpleGraph.comap_adj] <;>
    cases leafRelabel t x <;> cases leafRelabel t y <;> rfl

theorem feasible_flipTerminal {k n : ℕ} (G : SimpleGraph (Vertex k n))
    (t : Fin k) (X : Finset (Fin k)) :
    Feasible (flipTerminal G t) X ↔ Feasible G (X ∆ {t}) := by
  rw [feasible_iff_matchingOn, feasible_iff_matchingOn, flipTerminal,
    ← leafRelabel_retained (n := n) t X, matchingOn_comap_equiv]
  apply addLeaf_matchingOn
  intro ht
  change t ∉ X ∆ {t}
  simp [Finset.mem_symmDiff, ht]

/-- Flipping a whole set of terminal labels implements symmetric difference of states. -/
theorem exists_flipTerminals {k n : ℕ} (G : SimpleGraph (Vertex k n)) (F : Finset (Fin k)) :
    ∃ H : SimpleGraph (Vertex k (n + F.card)),
      ∀ X, Feasible H X ↔ Feasible G (X ∆ F) := by
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨G, fun X => ?_⟩
    have he : X ∆ (∅ : Finset (Fin k)) = X := symmDiff_bot X
    rw [he]
    exact Iff.rfl
  | @insert t F ht ih =>
    rw [Finset.card_insert_of_notMem ht, ← Nat.add_assoc]
    obtain ⟨H, hH⟩ := ih
    refine ⟨flipTerminal H t, fun X => ?_⟩
    rw [feasible_flipTerminal, hH, symmDiff_assoc]
    rw [Finset.symmDiff_eq_union (Finset.disjoint_singleton_left.mpr ht)]
    have he : ({t} ∪ F : Finset (Fin k)) = insert t F := by
      ext a
      simp
    rw [he]

private theorem infeasible_bot_one (k : ℕ) (X : Finset (Fin k)) :
    ¬ Feasible (⊥ : SimpleGraph (Vertex k 1)) X := by
  rw [feasible_iff_matchingOn]
  rintro ⟨f, -, hf⟩
  exact (hf (Sum.inr 0) trivial).1

private theorem feasible_bot_zero : Feasible (⊥ : SimpleGraph (Vertex 0 0)) ∅ := by
  rw [feasible_iff_matchingOn]
  refine ⟨id, fun _ => rfl, ?_⟩
  rintro (t | i) _
  · exact Fin.elim0 t
  · exact Fin.elim0 i

/-- The bound for normalized positive-terminal instances suffices for the full MMN bound. -/
theorem mmnStatement_of_normalized
    (h : ∀ (k n : ℕ) (G : SimpleGraph (Vertex k n)), 0 < k → Feasible G ∅ →
      ∃ (m : ℕ) (H : SimpleGraph (Vertex k m)),
        Equivalent G H ∧ k + m ≤ k + 2 * k.choose 2 * repairBound k) :
    MMNStatement := by
  intro k n G
  classical
  by_cases hF : ∃ X, Feasible G X
  · obtain ⟨X₀, hX₀⟩ := hF
    cases k with
    | zero =>
      refine ⟨0, ⊥, ?_, by simp [vertexBound]⟩
      have he (X : Finset (Fin 0)) : X = ∅ := by
        ext a
        exact Fin.elim0 a
      intro X
      rw [he X]
      exact iff_of_true (he X₀ ▸ hX₀) feasible_bot_zero
    | succ k =>
      obtain ⟨G', hG'⟩ := exists_flipTerminals G X₀
      have hnorm : Feasible G' ∅ := by
        apply (hG' ∅).2
        have he : (∅ : Finset (Fin (k + 1))) ∆ X₀ = X₀ :=
          bot_symmDiff X₀
        rwa [he]
      obtain ⟨m, H, hH, hm⟩ := h (k + 1) _ G' (Nat.succ_pos k) hnorm
      obtain ⟨K, hK⟩ := exists_flipTerminals H X₀
      refine ⟨m + X₀.card, K, ?_, ?_⟩
      · intro X
        calc
          Feasible G X ↔ Feasible G' (X ∆ X₀) := by
            rw [hG', symmDiff_symmDiff_cancel_right]
          _ ↔ Feasible H (X ∆ X₀) := hH _
          _ ↔ Feasible K X := (hK X).symm
      · have hc : X₀.card ≤ k + 1 := by simpa using Finset.card_le_univ X₀
        simp only [vertexBound, Nat.succ_ne_zero, ite_false]
        omega
  · refine ⟨1, ⊥, fun X => iff_of_false (fun hX => hF ⟨X, hX⟩)
      (infeasible_bot_one k X), ?_⟩
    by_cases hk : k = 0
    · simp [vertexBound, hk]
    · simp [vertexBound, hk]
      omega

end MMN
