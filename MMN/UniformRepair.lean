/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.RepairBorder

/-!
# Counting repair columns

Represent the supports of the successful borders in a common skew-coordinate space, then
apply the sparse row-support bound.
-/

namespace MMN
open Matrix
open scoped BigOperators Matrix Classical

variable {F W P : Type*} [Field F] [Fintype W] [LinearOrder W] [Fintype P]

/-- The optional index map for a state and one of the copy pairs. -/
def borderIndex (X : Finset W) (p : P) : (X ⊕ Bool) → (W ⊕ (P × Bool)) :=
  Sum.elim (fun x => .inl x.val) (fun b => .inr (p,b))

def terminalIndex (X : Finset W) : X → (W ⊕ (P × Bool)) := fun x => .inl x.val

/-- Restriction to a state and one clone pair is exactly the two-column border
    in the common residual matrix. -/
theorem submatrix_borderIndex (A : Matrix (W ⊕ (P × Bool)) (W ⊕ (P × Bool)) F)
    (hA : A.transpose = -A) (h2 : (2 : F) ≠ 0) (X : Finset W) (p : P) :
    A.submatrix (borderIndex X p) (borderIndex X p) =
      repairBorder (A.submatrix (terminalIndex X) (terminalIndex X))
        (fun i : X => A (.inl i.val) (.inr (p,false)))
        (fun i : X => A (.inl i.val) (.inr (p,true)))
        (A (.inr (p,false)) (.inr (p,true))) := by
  have hs (i j : W ⊕ (P × Bool)) : A j i = -A i j :=
    congrFun (congrFun hA i) j
  have hd (i : W ⊕ (P × Bool)) : A i i = 0 := by
    have hh := hs i i
    have hz : 2 * A i i = 0 := by linear_combination hh
    exact (mul_eq_zero.mp hz).resolve_left h2
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · cases j <;> rfl
  · cases i
    · exact hs (.inl j.val) (.inr (p,false))
    · exact hs (.inl j.val) (.inr (p,true))
  · cases i <;> cases j
    · exact hd (.inr (p,false))
    · rfl
    · exact hs (.inr (p,false)) (.inr (p,true))
    · exact hd (.inr (p,true))

/-- A common skew-coordinate representation of the repair supports of infeasible even
    states. A state with no successful border contributes the zero matrix. -/
theorem uniform_repair_representation
    (A : Matrix (W ⊕ (P × Bool)) (W ⊕ (P × Bool)) F)
    (hA : A.transpose = -A) (h2 : (2 : F) ≠ 0)
    (bad : Finset W → Prop)
    (hbad : ∀ X, bad X → (A.submatrix (terminalIndex X) (terminalIndex X)).det = 0)
    (hodd : ∀ X, bad X → ∀ i : X, Odd (Fintype.card {j : X // j ≠ i})) :
    ∃ R : Finset W → Matrix W W F,
      (∀ X, (R X).transpose = -R X) ∧
      ∀ X p, pairEval (fun i => A (.inl i) (.inr (p,false)))
        (fun i => A (.inl i) (.inr (p,true))) (R X) ≠ 0 ↔
          bad X ∧ (A.submatrix (borderIndex X p) (borderIndex X p)).det ≠ 0 := by
  classical
  let a (p : P) (i : W) := A (.inl i) (.inr (p,false))
  let b (p : P) (i : W) := A (.inl i) (.inr (p,true))
  let d (p : P) := A (.inr (p,false)) (.inr (p,true))
  have hrow (X : Finset W) : ∃ R : Matrix W W F, R.transpose = -R ∧
      ∀ p, pairEval (a p) (b p) R ≠ 0 ↔
        bad X ∧ (A.submatrix (borderIndex X p) (borderIndex X p)).det ≠ 0 := by
    by_cases hX : bad X
    · let e : X ↪ W := Function.Embedding.subtype (· ∈ X)
      let B := A.submatrix (terminalIndex X) (terminalIndex X)
      have hB : B.transpose = -B := by
        change (A.submatrix (terminalIndex X) (terminalIndex X)).transpose = _
        ext i j
        exact congrFun (congrFun hA (terminalIndex X i)) (terminalIndex X j)
      obtain ⟨R,hR,hr⟩ := repair_row_on_terminals e B a b d hB h2 (hbad X hX) (hodd X hX)
      refine ⟨R,hR,fun p => ?_⟩
      rw [submatrix_borderIndex A hA h2 X p]
      simp only [hX, true_and]
      exact (hr p).symm
    · exact ⟨0,by simp,fun p => by simp [hX]⟩
  choose R hs hr using hrow
  exact ⟨R,hs,hr⟩

/-- If every repair column is nonzero on some bad state and each bad state has at most `R`
    nonzero repair columns, the number of columns is at most `(|W| choose 2) * R`. -/
theorem uniform_repair_count
    (A : Matrix (W ⊕ (P × Bool)) (W ⊕ (P × Bool)) F)
    (hA : A.transpose = -A) (h2 : (2 : F) ≠ 0)
    (bad : Finset W → Prop) [DecidablePred bad]
    (hbad : ∀ X, bad X → (A.submatrix (terminalIndex X) (terminalIndex X)).det = 0)
    (hodd : ∀ X, bad X → ∀ i : X, Odd (Fintype.card {j : X // j ≠ i}))
    (R : ℕ)
    (hsparse : ∀ X, (Finset.univ.filter (fun p : P =>
      bad X ∧ (A.submatrix (borderIndex X p) (borderIndex X p)).det ≠ 0)).card ≤ R)
    (hcols : ∀ p : P, ∃ X, bad X ∧ (A.submatrix (borderIndex X p) (borderIndex X p)).det ≠ 0) :
    Fintype.card P ≤ (Fintype.card W).choose 2 * R := by
  classical
  obtain ⟨M,hM,hrep⟩ := uniform_repair_representation A hA h2 bad hbad hodd
  let a (p : P) (i : W) := A (.inl i) (.inr (p,false))
  let b (p : P) (i : W) := A (.inl i) (.inr (p,true))
  apply sparse_skew_evaluation_bound M a b R h2 hM
  · intro X
    have he : rowSupport (fun X p => pairEval (a p) (b p) (M X)) X =
        Finset.univ.filter (fun p : P => bad X ∧
          (A.submatrix (borderIndex X p) (borderIndex X p)).det ≠ 0) := by
      ext p
      simpa only [rowSupport,Finset.mem_filter,Finset.mem_univ,true_and] using hrep X p
    rw [he]
    exact hsparse X
  · intro p
    obtain ⟨X,hX⟩ := hcols p
    exact ⟨X,(hrep X p).mpr hX⟩

end MMN
