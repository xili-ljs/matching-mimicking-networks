/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Nat.Choose.Basic

/-!
# Terminal graphs and matching-mimicking networks

The vertex type separates labeled terminals from internal vertices. A state
retains its selected terminals and all internal vertices.
-/

namespace MMN

/-- Repair bound for a single terminal state. -/
def repairBound (k : ℕ) : ℕ := (5 * k).choose 2 + 3 * k

def vertexBound (k : ℕ) : ℕ :=
  if k = 0 then 1 else 2 * k + 2 * k.choose 2 * repairBound k

/-- Terminals are the left summand; internal vertices are the right summand. -/
abbrev Vertex (k n : ℕ) := Fin k ⊕ Fin n

/-- Retain the terminals in X and every internal vertex. -/
def retained {k n : ℕ} (X : Finset (Fin k)) : Set (Vertex k n) :=
  {v | match v with
       | Sum.inl t => t ∈ X
       | Sum.inr _ => True}

def Feasible {k n : ℕ} (G : SimpleGraph (Vertex k n))
    (X : Finset (Fin k)) : Prop :=
  ∃ M : (G.induce (retained (n := n) X)).Subgraph, M.IsPerfectMatching

/-- Two graphs on the same labeled terminal set are equivalent if they have the same
    feasible states. -/
def Equivalent {k n m : ℕ} (G : SimpleGraph (Vertex k n))
    (H : SimpleGraph (Vertex k m)) : Prop :=
  ∀ X : Finset (Fin k), Feasible G X ↔ Feasible H X

/-- Existence of a matching-mimicking network with the stated vertex bound. -/
def MMNStatement : Prop :=
  ∀ (k n : ℕ) (G : SimpleGraph (Vertex k n)),
    ∃ (m : ℕ) (H : SimpleGraph (Vertex k m)),
      Equivalent G H ∧ k + m ≤ vertexBound k

/-- Lower-bound statement for the grid construction with `4*m` terminals. The mimicking
    graph may be any finite simple graph on those terminals. -/
def QuadraticLowerBound : Prop :=
  ∀ m : ℕ, 0 < m → ∃ (n : ℕ) (G : SimpleGraph (Vertex (4*m) n)),
    ∀ (q : ℕ) (H : SimpleGraph (Vertex (4*m) q)),
      Equivalent G H → m*m ≤ 4*m + q + 2*m

end MMN
