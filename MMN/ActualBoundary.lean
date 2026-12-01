/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.BackgroundPartition
import MMN.PaddedRootWitness

/-!
# Boundary of the regular-block decomposition

Bound the boundary by `5*k` and establish the closure and matching-witness properties
used in the matrix argument.
-/

namespace MMN
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The boundary consists of terminals, unreserved internal barrier vertices, and vertices
    outside the barrier and regular blocks whose fixed mates belong to the barrier. Its
    cardinality is at most `5*k`. -/
theorem actual_boundary_budget {G : SimpleGraph V} {S I : Set V}
    (C : OddBarrier G S) (T : Finset V) (k : ℕ)
    (hI : I ⊆ S) (hT : ∀ x ∈ S, x ∉ I → x ∈ T) (hTk : T.card ≤ k)
    (f : V → V) (hf : Function.Involutive f)
    (hm : ∀ x ∈ I, G.Adj x (f x) ∧ f x ∈ I)
    (a : (regularOdd C I f) → V) (ha : Function.Injective a)
    (har : ∀ c, crossingEndpoints C I f c.val = {a c} ∧
      a c ∈ internalBarrier C I ∧ f (a c) ∈ C.D c.val ∧
      (C.D c.val : Set V) ⊆ I ∧ MatchingOn G ((C.D c.val : Set V) \ {f (a c)})) :
    let B := internalBarrier C I
    let R := regularOdd C I f
    let A := (Finset.univ : Finset R).image a
    let blocks := R.biUnion C.D
    let rest := (Finset.univ.filter (fun x => x ∈ I)) \ (B ∪ blocks)
    let E := rest.filter (fun x => f x ∈ B)
    (T ∪ (B \ A) ∪ E).card ≤ 5*k := by
  classical
  dsimp only
  let B := internalBarrier C I
  let R := regularOdd C I f
  let A := (Finset.univ : Finset R).image a
  let blocks := R.biUnion C.D
  let rest := (Finset.univ.filter (fun x => x ∈ I)) \ (B ∪ blocks)
  let E := rest.filter (fun x => f x ∈ B)
  have hAsub : A ⊆ B := by
    intro x hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
    exact (har c).2.1
  have hAcard : A.card = R.card := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_coe]
  have hbudget : B.card - R.card ≤ 2*k := actual_single_cross_budget C T k hI hT hTk f hf hm
  have hE : E.card ≤ B.card - R.card := (background_partition C hI f hf hm a ha har).1
  have hBA : (B \ A).card = B.card - R.card := by
    rw [Finset.card_sdiff_of_subset hAsub, hAcard]
  change (T ∪ (B \ A) ∪ E).card ≤ 5*k
  have h₁ := Finset.card_union_le (T ∪ (B \ A)) E
  have h₂ := Finset.card_union_le T (B \ A)
  omega

/-- An odd-barrier block has no edge to an internal vertex outside the barrier and its own
    block. This gives the zero pattern used in Schur elimination and in lifting root edges. -/
theorem regular_block_no_external_edge {G : SimpleGraph V} {S I : Set V}
    (C : OddBarrier G S) (hI : I ⊆ S) (c : Fin C.m)
    {x y : V} (hx : x ∈ C.D c) (hy : y ∈ I) (hyB : y ∉ internalBarrier C I)
    (hyD : y ∉ C.D c) : ¬ G.Adj x y := by
  intro h
  have hyB' : y ∉ C.B := fun hb => hyB (Finset.mem_filter.mpr ⟨hb,hy⟩)
  exact hyD (C.Dclosed c x hx y (hI hy) h hyB')

/-- A Schur witness on the mandatory interior J, a root r, and an external vertex w gives a local edge witness using barrier closure. -/
theorem actual_root_local_witness {G : SimpleGraph V} {S I : Set V}
    (C : OddBarrier G S) (hI : I ⊆ S) (c : Fin C.m)
    (J : Set V) (r w : V) (hr : r ∈ C.D c)
    (hJ : J ⊆ I) (hJB : ∀ x ∈ J, x ∉ internalBarrier C I)
    (hC : (C.D c : Set V) ⊆ J ∪ {r})
    (hM : MatchingOn G (J ∪ {r} ∪ {w})) :
    MatchingOn G ((C.D c : Set V) ∪ {w}) := by
  apply matchingOn_odd_block_plus_one G (J ∪ {r} ∪ {w}) (C.D c) w
  · intro x hx
    exact Or.inl (hC hx)
  · exact Or.inr rfl
  · exact C.Dodd c
  · intro x hx y hy hadj
    rcases hy with (hy | hy) | hy
    · left
      by_contra hn
      exact (regular_block_no_external_edge C hI c hx (hJ hy) (hJB y hy) hn) hadj
    · left
      have he : y = r := hy
      rwa [he]
    · exact Or.inr hy
  · exact hM

end MMN
