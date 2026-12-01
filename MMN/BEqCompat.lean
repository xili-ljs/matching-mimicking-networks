/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

/-
Compatibility shim for the pinned Mathlib revision (`v4.34.1`,
`d13f23b723b8a846827a245b89c10fc7d3f11612`).

In this revision, `List` membership is decided by
`List.instDecidableMemOfLawfulBEq`, so a `LawfulBEq` instance is required for the
element type.  Lean's core supplies `Sum.instBEq` but no lawful instance for
`Sum`; consequently `Decidable (p ∈ l)` fails for lists of
`Vertex k n = Fin k ⊕ Fin n` and of pairs of vertices, which the executable
edge-list representation relies on (`MMN.EdgeListGraph.adjacent`).

The instance below is the standard lawful instance for `Sum.instBEq`: matching
compares the two constructors by the corresponding component comparison.  
-/

universe u v

namespace MMN

instance instLawfulBEqSum {α : Type u} {β : Type v} [BEq α] [BEq β]
    [LawfulBEq α] [LawfulBEq β] : LawfulBEq (α ⊕ β) :=
  { toReflBEq :=
      { rfl := by
          intro a
          cases a with
          | inl a => exact (ReflBEq.rfl : (a == a) = true)
          | inr b => exact (ReflBEq.rfl : (b == b) = true) }
    eq_of_beq := by
      intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          have h' : (a == b) = true := h
          exact congrArg Sum.inl (LawfulBEq.eq_of_beq h')
        | inr b => cases h
      | inr a =>
        cases b with
        | inl b => cases h
        | inr b =>
          have h' : (a == b) = true := h
          exact congrArg Sum.inr (LawfulBEq.eq_of_beq h') }

end MMN
