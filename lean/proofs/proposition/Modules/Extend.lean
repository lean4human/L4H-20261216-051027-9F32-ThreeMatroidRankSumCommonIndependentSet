import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

open Matrix

namespace Common382

variable {K D : Type} [Fintype K] [Fintype D]

def column (X : Matrix K D (ZMod 2)) (j : D) := fun i => X i j

omit [Fintype D] in
theorem left_col (d : Matrix K K (ZMod 2)) (X : Matrix K D (ZMod 2)) (j : D) :
    column (d * X) j = d *ᵥ column X j := rfl

omit [Fintype K] in
theorem right_col (X Y : Matrix K D (ZMod 2)) (b : Matrix D D (ZMod 2)) (j : D)
    (agree : ∀ i, b i j ≠ 0 → column X i = column Y i) :
    column (X * b) j = column (Y * b) j := by
  funext a
  change (X * b) a j = (Y * b) a j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases z : b i j = 0
  · simp [z]
  · exact congrArg (· * b i j) (congrFun (agree i z) a)

/-- Solve for a matrix column by column, in order of increasing degree. -/
theorem extend_columns (d : Matrix K K (ZMod 2)) (b : Matrix D D (ZMod 2))
    (L : Matrix K D (ZMod 2)) (deg : D → ℕ) (ok : D → (K → ZMod 2) → Prop)
    (lower : ∀ i j, b i j ≠ 0 → deg i < deg j)
    (sq : b * b = 0) (comm : d * L = L * b)
    (provide : ∀ (j : D) (X : Matrix K D (ZMod 2)),
      (∀ i, b i j ≠ 0 → ok i (column X i)) →
      d *ᵥ column (L + X * b) j = 0 →
      ∃ w, ok j w ∧ d *ᵥ w = column (L + X * b) j) :
    ∃ X : Matrix K D (ZMod 2), (∀ j, ok j (column X j)) ∧ d * X = L + X * b := by
  classical
  have partials (n : ℕ) : ∃ X : Matrix K D (ZMod 2), ∀ j, deg j < n →
      ok j (column X j) ∧ column (d * X) j = column (L + X * b) j := by
    induction n with
    | zero => exact ⟨0, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
    | succ n ih =>
      obtain ⟨X, hX⟩ := ih
      have next (j : D) (hj : deg j = n) :
          ∃ w, ok j w ∧ d *ᵥ w = column (L + X * b) j := by
        have prev (i : D) (hi : b i j ≠ 0) := hX i (hj ▸ lower i j hi)
        apply provide j X (fun i hi => (prev i hi).1)
        have he := right_col (d * X) (L + X * b) b j (fun i hi => (prev i hi).2)
        rw [← left_col, Matrix.mul_add, comm, ← Matrix.mul_assoc]
        change column (L * b) j + column (d * X * b) j = 0
        rw [he, Matrix.add_mul, Matrix.mul_assoc, sq, Matrix.mul_zero, add_zero]
        funext a
        exact CharTwo.add_self_eq_zero _
      choose! w hw using next
      let Y : Matrix K D (ZMod 2) :=
        Matrix.of fun a j => if deg j = n then w j a else X a j
      have keep (i : D) (hi : deg i < n) : column Y i = column X i := by
        funext a
        simp [column, Y, hi.ne]
      refine ⟨Y, fun j hj => ?_⟩
      have step := right_col Y X b j fun i hi =>
        keep i (Nat.lt_of_lt_of_le (lower i j hi) (Nat.le_of_lt_succ hj))
      have rhs : column (L + Y * b) j = column (L + X * b) j :=
        congrArg (column L j + ·) step
      rw [rhs, left_col]
      by_cases h : deg j = n
      · have eq : column Y j = w j := by funext a; simp [column, Y, h]
        rw [eq]
        exact hw j h
      · have lt : deg j < n := by omega
        rw [keep j lt]
        exact hX j lt
  obtain ⟨X,hX⟩ := partials (Finset.univ.sup deg + 1)
  have all (j : D) := hX j (Nat.lt_succ_of_le (Finset.le_sup (f := deg) (Finset.mem_univ j)))
  exact ⟨X, fun j => (all j).1, Matrix.ext fun i j => congrFun (all j).2 i⟩

end Common382
