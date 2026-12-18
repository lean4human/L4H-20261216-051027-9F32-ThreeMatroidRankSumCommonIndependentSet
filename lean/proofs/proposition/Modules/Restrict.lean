import Extend
import Trace

open Matrix
namespace Common382

variable {K D : Type}

noncomputable def cut (A : D → Prop) (X : Matrix K D (ZMod 2)) :
    Matrix K D (ZMod 2) := by
  classical
  exact Matrix.of fun i j => if A j then X i j else 0

theorem cut_yes {A : D → Prop} (X : Matrix K D (ZMod 2)) {j : D} (hj : A j) (i : K) :
    cut A X i j = X i j := by classical simp [cut, hj]

theorem cut_no {A : D → Prop} (X : Matrix K D (ZMod 2)) {j : D} (hj : ¬ A j) (i : K) :
    cut A X i j = 0 := by classical simp [cut, hj]

theorem cut_nonzero {A : D → Prop} {X : Matrix K D (ZMod 2)} {i : K} {j : D}
    (h : cut A X i j ≠ 0) : A j ∧ X i j ≠ 0 := by
  by_cases hj : A j
  · rw [cut_yes X hj] at h
    exact ⟨hj,h⟩
  · exact False.elim (h (cut_no X hj i))

theorem cut_comp {J : Type} [Fintype K] (A : D → Prop) (B : K → Prop)
    (X : Matrix K D (ZMod 2)) (Y : Matrix J K (ZMod 2))
    (valid : ∀ i j, A j → X i j ≠ 0 → B i) :
    cut B Y * cut A X = cut A (Y * X) := by
  ext i j
  by_cases hj : A j
  · rw [cut_yes _ hj, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [cut_yes _ hj]
    by_cases hk : X k j = 0
    · simp [hk]
    · rw [cut_yes Y (valid k j hj hk)]
  · rw [cut_no _ hj, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [cut_no _ hj, mul_zero]

theorem cut_sq [Fintype D] (A : D → Prop) (d : Matrix D D (ZMod 2))
    (valid : ∀ i j, A j → d i j ≠ 0 → A i) (sq : d * d = 0) :
    cut A d * cut A d = 0 := by
  rw [cut_comp A A d d valid, sq]
  ext i j
  by_cases h : A j
  · exact cut_yes _ h i
  · exact cut_no _ h i

theorem cut_left [Fintype K] (A : K → Prop) (d : Matrix K K (ZMod 2))
    (X : Matrix K D (ZMod 2)) (valid : ∀ i j, X i j ≠ 0 → A i) :
    cut A d * X = d * X := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : X k j = 0
  · simp [hk]
  · rw [cut_yes _ (valid k j hk)]

theorem obstruction [Fintype K] [Fintype D] (A : K → Prop) (B : D → Prop)
    (zeroK : K) (zeroD : D) (hz : A zeroK)
    (d : Matrix K K (ZMod 2)) (b : Matrix D D (ZMod 2))
    (g : Matrix D K (ZMod 2)) (h P : Matrix K D (ZMod 2))
    (closed : ∀ i j, A j → d i j ≠ 0 → A i)
    (valid : ∀ i j, A j → g i j ≠ 0 → B i)
    (pvalid : ∀ i j, P i j ≠ 0 → A i)
    (chain : b * g = g * d)
    (filling : h = d * P + P * cut B b)
    (g0 : g zeroD zeroK = 1) (h0 : h zeroK zeroD = 1)
    (gother : ∀ i, g i zeroK ≠ 0 → i = zeroD)
    (avoid : ∀ i, i ≠ zeroK → A i → ∀ j, g j i ≠ 0 → h i j = 0) : False := by
  apply trace_obstruction zeroK (cut A d) (cut B b) (cut A g) h P
  · rw [cut_comp A B g b valid, cut_comp A A d g closed, chain]
  · rw [cut_left A d P pvalid, filling]
  · rw [Matrix.mul_apply, Finset.sum_eq_single zeroD]
    · rw [cut_yes _ hz, g0, h0, mul_one]
    · intro j _ hj
      have hgj : g j zeroK = 0 := Classical.byContradiction fun ne => hj (gother j ne)
      rw [cut_yes _ hz, hgj, mul_zero]
    · simp
  · intro i hi j hj
    exact avoid i hi (cut_nonzero hj).1 j (cut_nonzero hj).2

end Common382
