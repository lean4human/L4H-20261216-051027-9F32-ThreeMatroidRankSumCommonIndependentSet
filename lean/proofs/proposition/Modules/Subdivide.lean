import Extend
import Chains

namespace Common382

open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [PartialOrder β]

/-- Cone the subdivided boundary from the image of each nonempty face. -/
theorem subdivide (f : Finset α → β) (mono : Monotone f) :
    ∃ g : Matrix (Finset β) (Finset α) (ZMod 2),
      bd * g = g * bd ∧ g ∅ ∅ = 1 ∧ ∀ W S, g W S ≠ 0 →
      W.card = S.card ∧ (∀ x ∈ W, ∃ T : Finset α, T.Nonempty ∧ T ⊆ S ∧ f T = x) ∧
      (∀ x ∈ W, ∀ y ∈ W, x ≤ y ∨ y ≤ x) := by
  have low (I S : Finset α) (hi : bd I S ≠ 0) : I ⊆ S ∧ I.card + 1 = S.card := by
    unfold bd at hi
    rw [Matrix.of_apply] at hi
    obtain ⟨x, hx, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have e : S.erase x = I := by simpa using ne
    subst I
    exact ⟨Finset.erase_subset _ _, Finset.card_erase_add_one hx⟩
  let ok (S : Finset α) (w : Finset β → ZMod 2) :=
    (S = ∅ → w ∅ = 1) ∧ ∀ W, w W ≠ 0 →
      W.card = S.card ∧ (∀ x ∈ W, ∃ T : Finset α, T.Nonempty ∧ T ⊆ S ∧ f T = x) ∧
      (∀ x ∈ W, ∀ y ∈ W, x ≤ y ∨ y ≤ x)
  have provide (S : Finset α) (X : Matrix (Finset β) (Finset α) (ZMod 2))
      (prev : ∀ I, bd I S ≠ 0 → ok I (column X I))
      (cycle : bd *ᵥ column (0 + X * bd) S = 0) :
      ∃ w, ok S w ∧ bd *ᵥ w = column (0 + X * bd) S := by
    rw [zero_add] at cycle ⊢
    by_cases hS : S = ∅
    · subst S
      refine ⟨column (1 : Matrix (Finset β) (Finset β) (ZMod 2)) (∅ : Finset β),
        ⟨fun _ => by simp [column], ?_⟩, ?_⟩
      · intro W hw
        have e : W = ∅ := by simpa [column, Matrix.one_apply] using hw
        subst W
        simp
      · rw [← left_col, Matrix.mul_one]
        funext W
        unfold column
        rw [Matrix.mul_apply, sum_bd]
        simp [bd]
    · refine ⟨cone (f S) *ᵥ column (X * bd) S, ⟨fun h => (hS h).elim, ?_⟩, ?_⟩
      · intro W hw
        rw [Matrix.mulVec, dotProduct] at hw
        obtain ⟨T, _, hit⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
        have hc := left_ne_zero_of_mul hit
        have ht := right_ne_zero_of_mul hit
        obtain ⟨fresh, rfl⟩ := cone_support hc
        simp only [column, Matrix.mul_apply] at ht
        obtain ⟨I, _, step⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
        have hx := left_ne_zero_of_mul step
        have hi := right_ne_zero_of_mul step
        obtain ⟨sub, card⟩ := low _ _ hi
        obtain ⟨size, image, chain⟩ := (prev I hi).2 T hx
        have upper (x : β) (h : x ∈ T) : x ≤ f S := by
          obtain ⟨J, _, hJ, rfl⟩ := image x h
          exact mono (Finset.Subset.trans hJ sub)
        refine ⟨by rw [Finset.card_insert_of_notMem fresh, size, card], ?_, ?_⟩
        · intro x h
          rcases Finset.mem_insert.mp h with rfl | h
          · exact ⟨S, Finset.nonempty_iff_ne_empty.mpr hS, Finset.Subset.refl _, rfl⟩
          · obtain ⟨J, hJ, hI, eq⟩ := image x h
            exact ⟨J, hJ, Finset.Subset.trans hI sub, eq⟩
        · intro x hx' y hy
          rcases Finset.mem_insert.mp hx' with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Or.inl le_rfl
          · exact Or.inr (upper y hy)
          · exact Or.inl (upper x hx')
          · exact chain x hx' y hy
      · have h := cone_bd_vec (f S) (column (X * bd) S)
        rw [cycle, Matrix.mulVec_zero, zero_add] at h
        exact h
  obtain ⟨g, good, eq⟩ := extend_columns bd bd 0 Finset.card ok
    (fun I S h => (low I S h).2.le) bd_sq (by simp) provide
  exact ⟨g, by simpa using eq, (good ∅).1 rfl, fun W S => (good S).2 W⟩


end Common382
