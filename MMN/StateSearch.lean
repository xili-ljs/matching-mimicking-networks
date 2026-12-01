/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Bounded state search

Depth-first search enumerates subsets up to a cardinality cutoff, stopping at the first
witness. The complete traversal determines the binomial query budget.
-/

open scoped BigOperators symmDiff

namespace MMN

/-- Deterministic first-success search, with the number of tested entries. -/
structure FirstSuccess (α : Type*) where
  value : Option α
  tests : ℕ

def firstSuccess {α : Type*} (test : α → Bool) : List α → FirstSuccess α
  | [] => ⟨none,0⟩
  | x :: xs =>
    if test x then ⟨some x,1⟩
    else let R := firstSuccess test xs; ⟨R.value,R.tests+1⟩

theorem firstSuccess_sound {α : Type*} (test : α → Bool) (xs : List α) (x : α)
    (h : (firstSuccess test xs).value = some x) : x ∈ xs ∧ test x = true := by
  induction xs with
  | nil => simp [firstSuccess] at h
  | cons y ys ih =>
    by_cases ht : test y = true
    · have he : y = x := by simpa [firstSuccess,ht] using h
      subst x
      exact ⟨by simp,ht⟩
    · obtain ⟨hm,hx⟩ := ih (by simpa [firstSuccess,ht] using h)
      exact ⟨List.mem_cons_of_mem _ hm,hx⟩

theorem firstSuccess_none_iff {α : Type*} (test : α → Bool) (xs : List α) :
    (firstSuccess test xs).value = none ↔ ∀ x ∈ xs, test x = false := by
  induction xs with
  | nil => simp [firstSuccess]
  | cons x xs ih =>
    cases ht : test x <;> simp [firstSuccess,ht,ih]

theorem firstSuccess_tests_le {α : Type*} (test : α → Bool) (xs : List α) :
    (firstSuccess test xs).tests ≤ xs.length := by
  induction xs with
  | nil => simp [firstSuccess]
  | cons x xs ih =>
    cases ht : test x with
    | false => simpa [firstSuccess,ht] using Nat.succ_le_succ ih
    | true => simp [firstSuccess,ht]

/-- A depth-first search of subsets, allowing at most `budget` new elements.
The result records the first accepted subset and the number of predicate calls. -/
structure StateSearchResult (α : Type*) where
  witness : Option (Finset α)
  tests : ℕ

def searchStates {α : Type*} [DecidableEq α] (test : Finset α → Bool) :
    List α → ℕ → Finset α → StateSearchResult α
  | [], _, acc => ⟨if test acc then some acc else none, 1⟩
  | _ :: _, 0, acc => ⟨if test acc then some acc else none, 1⟩
  | a :: xs, b + 1, acc =>
    let left := searchStates test xs (b + 1) acc
    match left.witness with
    | some _ => left
    | none =>
      let right := searchStates test xs b (insert a acc)
      ⟨right.witness, left.tests + right.tests⟩

/-- Number of leaves in a complete bounded-subset traversal, bounding the
    number of predicate calls when the search stops at its first witness. -/
def stateLeaves : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | k + 1, b + 1 => stateLeaves k (b + 1) + stateLeaves k b

/-- The states visited by the search if no branch succeeds early. -/
def SearchState {α : Type*} [DecidableEq α] :
    List α → ℕ → Finset α → Finset α → Prop
  | [], _, acc, X => X = acc
  | _ :: _, 0, acc, X => X = acc
  | a :: xs, b + 1, acc, X =>
    SearchState xs (b + 1) acc X ∨ SearchState xs b (insert a acc) X

theorem searchStates_tests_le {α : Type*} [DecidableEq α] (test : Finset α → Bool)
    (xs : List α) (b : ℕ) (acc : Finset α) :
    (searchStates test xs b acc).tests ≤ stateLeaves xs.length b := by
  induction xs generalizing b acc with
  | nil => simp [searchStates, stateLeaves]
  | cons a xs ih =>
    cases b with
    | zero => simp [searchStates, stateLeaves]
    | succ b =>
      cases h : (searchStates test xs (b + 1) acc).witness with
      | none =>
        simpa only [searchStates, h, List.length_cons, stateLeaves] using
          Nat.add_le_add (ih (b + 1) acc) (ih b (insert a acc))
      | some X =>
        simpa only [searchStates, h, List.length_cons, stateLeaves] using
          (ih (b + 1) acc).trans (Nat.le_add_right _ _)

theorem searchStates_sound {α : Type*} [DecidableEq α] (test : Finset α → Bool)
    (xs : List α) (b : ℕ) (acc X : Finset α)
    (h : (searchStates test xs b acc).witness = some X) :
    SearchState xs b acc X ∧ test X = true := by
  induction xs generalizing b acc with
  | nil =>
    by_cases ht : test acc = true
    · have he : acc = X := by simpa [searchStates, ht] using h
      subst X
      exact ⟨rfl, ht⟩
    · simp [searchStates, ht] at h
  | cons a xs ih =>
    cases b with
    | zero =>
      by_cases ht : test acc = true
      · have he : acc = X := by simpa [searchStates, ht] using h
        subst X
        exact ⟨rfl, ht⟩
      · simp [searchStates, ht] at h
    | succ b =>
      cases hl : (searchStates test xs (b + 1) acc).witness with
      | none =>
        have hr : (searchStates test xs b (insert a acc)).witness = some X := by
          simpa only [searchStates, hl] using h
        obtain ⟨hs, ht⟩ := ih b (insert a acc) hr
        exact ⟨Or.inr hs, ht⟩
      | some Y =>
        have he : Y = X := by simpa [searchStates, hl] using h
        subst Y
        obtain ⟨hs, ht⟩ := ih (b + 1) acc hl
        exact ⟨Or.inl hs, ht⟩

theorem searchStates_none_iff {α : Type*} [DecidableEq α] (test : Finset α → Bool)
    (xs : List α) (b : ℕ) (acc : Finset α) :
    (searchStates test xs b acc).witness = none ↔
      ∀ X, SearchState xs b acc X → test X = false := by
  induction xs generalizing b acc with
  | nil =>
    by_cases ht : test acc = true <;> simp [searchStates, SearchState, ht]
  | cons a xs ih =>
    cases b with
    | zero =>
      by_cases ht : test acc = true <;> simp [searchStates, SearchState, ht]
    | succ b =>
      cases hl : (searchStates test xs (b + 1) acc).witness with
      | none =>
        have hleft := (ih (b + 1) acc).mp hl
        change (searchStates test (a :: xs) (b + 1) acc).witness = none ↔ _
        simp only [searchStates, hl, SearchState]
        rw [ih b (insert a acc)]
        constructor
        · intro hr X hX
          exact hX.elim (hleft X) (hr X)
        · intro h X hX
          exact h X (Or.inr hX)
      | some Y =>
        have hy := searchStates_sound test xs (b + 1) acc Y hl
        simp only [searchStates, hl, Option.some_ne_none, false_iff, SearchState]
        intro h
        have hf := h Y (Or.inl hy.1)
        rw [hy.2] at hf
        contradiction

/-- Cardinality bound on the set of leaves, even when the input contains duplicates. -/
theorem stateLeaves_le_pow (k b : ℕ) : stateLeaves k b ≤ 2 ^ k := by
  induction k generalizing b with
  | zero => simp [stateLeaves]
  | succ k ih =>
    cases b with
    | zero =>
      simp only [stateLeaves]
      rw [pow_succ]
      have h : 0 < (2 : ℕ) ^ k := pow_pos (by decide) _
      omega
    | succ b =>
      rw [stateLeaves, pow_succ]
      have h := Nat.add_le_add (ih (b + 1)) (ih b)
      omega

/-- Every subset of the remaining list with at most `b` elements occurs as an
    extension of the accumulator in the complete traversal. -/
theorem searchState_of_subset {α : Type*} [DecidableEq α]
    (xs : List α) (b : ℕ) (acc U : Finset α)
    (hU : ∀ x ∈ U, x ∈ xs) (hc : U.card ≤ b) :
    SearchState xs b acc (acc ∪ U) := by
  induction xs generalizing b acc U with
  | nil =>
    have he : U = ∅ := by
      ext x
      constructor
      · intro hx
        exact False.elim (by simpa using hU x hx)
      · intro hx
        exact False.elim (by simpa using hx)
    simp [SearchState, he]
  | cons a xs ih =>
    cases b with
    | zero =>
      have he : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
      simp [SearchState, he]
    | succ b =>
      change SearchState xs (b + 1) acc (acc ∪ U) ∨
        SearchState xs b (insert a acc) (acc ∪ U)
      by_cases ha : a ∈ U
      · right
        have htail : ∀ x ∈ U.erase a, x ∈ xs := by
          intro x hx
          have hh := hU x (Finset.mem_of_mem_erase hx)
          rcases List.mem_cons.mp hh with h | h
          · exact False.elim ((Finset.mem_erase.mp hx).1 h)
          · exact h
        have hcard : (U.erase a).card ≤ b := by
          rw [Finset.card_erase_of_mem ha]
          omega
        have he : insert a acc ∪ U.erase a = acc ∪ U := by
          ext x
          by_cases hx : x = a
          · subst x
            simp [ha]
          · simp [hx]
        rw [← he]
        exact ih b (insert a acc) (U.erase a) htail hcard
      · left
        apply ih (b + 1) acc U ?_ hc
        intro x hx
        rcases List.mem_cons.mp (hU x hx) with h | h
        · exact False.elim (ha (h ▸ hx))
        · exact h

/-- The cardinality of a visited state exceeds that of the accumulator by at most the budget. -/
theorem SearchState.card_le {α : Type*} [DecidableEq α]
    (xs : List α) (b : ℕ) (acc X : Finset α) (h : SearchState xs b acc X) :
    X.card ≤ acc.card + b := by
  induction xs generalizing b acc with
  | nil =>
    change X = acc at h
    subst X
    omega
  | cons a xs ih =>
    cases b with
    | zero =>
      change X = acc at h
      subst X
      simp
    | succ b =>
      change SearchState xs (b + 1) acc X ∨ SearchState xs b (insert a acc) X at h
      rcases h with h | h
      · exact ih (b + 1) acc h
      · have h₁ := ih b (insert a acc) h
        have h₂ : (insert a acc).card ≤ acc.card + 1 := Finset.card_insert_le _ _
        omega

/-- The number of subsets of size at most `b`, as a sum of binomial coefficients. -/
def choosePrefix (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | b + 1 => choosePrefix k b + k.choose (b + 1)

private theorem choosePrefix_zero_left (b : ℕ) : choosePrefix 0 b = 1 := by
  induction b with
  | zero => rfl
  | succ b ih => simp [choosePrefix, ih]

private theorem choosePrefix_pascal (k b : ℕ) :
    choosePrefix (k + 1) (b + 1) = choosePrefix k (b + 1) + choosePrefix k b := by
  induction b with
  | zero => simp [choosePrefix, Nat.choose_succ_succ'] <;> omega
  | succ b ih =>
    simp only [choosePrefix, Nat.choose_succ_succ'] at ih ⊢
    omega

theorem stateLeaves_eq_choosePrefix (k b : ℕ) : stateLeaves k b = choosePrefix k b := by
  induction k generalizing b with
  | zero => simp [stateLeaves, choosePrefix_zero_left]
  | succ k ih =>
    cases b with
    | zero => rfl
    | succ b => rw [stateLeaves, ih, ih, choosePrefix_pascal]

theorem choosePrefix_eq_sum (k b : ℕ) :
    choosePrefix k b = ∑ j ∈ Finset.range (b + 1), k.choose j := by
  induction b with
  | zero => simp [choosePrefix]
  | succ b ih => rw [choosePrefix, Finset.sum_range_succ, ih]

theorem choosePrefix_le_pow (k b : ℕ) (hk : 2 ≤ k) :
    choosePrefix k b ≤ 2 * k ^ b := by
  induction b with
  | zero => simp [choosePrefix]
  | succ b ih =>
    have h₁ := Nat.choose_le_pow k (b + 1)
    have h₂ : 2 * k ^ b ≤ k ^ (b + 1) := by
      rw [pow_succ, Nat.mul_comm (k ^ b) k]
      exact Nat.mul_le_mul_right _ hk
    rw [choosePrefix]
    omega

/-- Compare state predicates in the coordinate system obtained by flipping `Y`. -/
def compareStates {k : ℕ} (left right : Finset (Fin k) → Bool)
    (labels : List (Fin k)) (Y : Finset (Fin k)) (b : ℕ) : StateSearchResult (Fin k) :=
  searchStates (fun Z => left (Z ∆ Y) != right (Z ∆ Y)) labels b ∅

/-- A failed bounded search establishes equality throughout the bounded domain. -/
theorem compareStates_none_iff {k : ℕ} (left right : Finset (Fin k) → Bool)
    (labels : List (Fin k)) (Y : Finset (Fin k)) (b : ℕ)
    (hlabels : ∀ x : Fin k, x ∈ labels) :
    (compareStates left right labels Y b).witness = none ↔
      ∀ Z : Finset (Fin k), Z.card ≤ b → left (Z ∆ Y) = right (Z ∆ Y) := by
  unfold compareStates
  rw [searchStates_none_iff]
  constructor
  · intro h Z hZ
    have hs := searchState_of_subset labels b (∅ : Finset (Fin k)) Z
      (fun x _ => hlabels x) hZ
    have hz := h Z (by simpa only [Finset.empty_union] using hs)
    simpa using hz
  · intro h Z hZ
    have hc := SearchState.card_le labels b (∅ : Finset (Fin k)) Z hZ
    have he := h Z (by simpa using hc)
    simp [he]

/-- If a difference can only occur in the bounded domain, the bounded search is exact. -/
theorem compareStates_exact {k : ℕ} (left right : Finset (Fin k) → Bool)
    (labels : List (Fin k)) (Y : Finset (Fin k)) (b : ℕ)
    (hlabels : ∀ x : Fin k, x ∈ labels)
    (hout : ∀ Z : Finset (Fin k), b < Z.card → left (Z ∆ Y) = right (Z ∆ Y)) :
    (compareStates left right labels Y b).witness = none ↔ ∀ X, left X = right X := by
  rw [compareStates_none_iff left right labels Y b hlabels]
  constructor
  · intro h X
    have he : (X ∆ Y) ∆ Y = X := by
      ext t
      by_cases hX : t ∈ X <;> by_cases hY : t ∈ Y <;>
        simp [Finset.mem_symmDiff, hX, hY]
    by_cases hc : (X ∆ Y).card ≤ b
    · simpa only [he] using h (X ∆ Y) hc
    · simpa only [he] using hout (X ∆ Y) (lt_of_not_ge hc)
  · intro h Z _
    exact h _

/-- Increasing the cardinality cutoff cannot decrease the subset count. -/
theorem choosePrefix_mono (k : ℕ) {a b : ℕ} (h : a ≤ b) :
    choosePrefix k a ≤ choosePrefix k b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
  | succ b ih =>
    by_cases hab : a ≤ b
    · apply (ih hab).trans
      rw [choosePrefix]
      omega
    · have ha : a = b + 1 := by omega
      rw [ha]

/-- The capped enumeration bound used in both terminal coordinate systems. -/
def stateBudget (k r : ℕ) : ℕ := choosePrefix k (min k (r + 2))

theorem stateBudget_eq_sum (k r : ℕ) :
    stateBudget k r = ∑ j ∈ Finset.range (min k (r + 2) + 1), k.choose j :=
  choosePrefix_eq_sum _ _

theorem stateBudget_le_exponential (k r : ℕ) : stateBudget k r ≤ 2 ^ k := by
  unfold stateBudget
  rw [← stateLeaves_eq_choosePrefix]
  exact stateLeaves_le_pow _ _

theorem stateBudget_le_polynomial (k r : ℕ) (hk : 2 ≤ k) :
    stateBudget k r ≤ 2 * k ^ (r + 2) := by
  exact (choosePrefix_mono k (min_le_right k (r + 2))).trans
    (choosePrefix_le_pow k (r + 2) hk)

end MMN
