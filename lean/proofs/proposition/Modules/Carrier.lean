import Restrict
import Chains
import Flags

open Matrix
open scoped Classical

namespace Common382

theorem face_step {α : Type} [Fintype α] [DecidableEq α] {S T : Finset α}
    (h : bd S T ≠ 0) : S ⊆ T ∧ T.card = S.card + 1 := by
  have ex : ∃ x ∈ T, T.erase x = S := by
    by_contra! no
    apply h
    exact Finset.sum_eq_zero fun x hx => by simp [no x hx]
  obtain ⟨x,hx,rfl⟩ := ex
  exact ⟨Finset.erase_subset _ _, (Finset.card_erase_add_one hx).symm⟩

theorem product_term {K D : Type} [Fintype D] {X : Matrix K D (ZMod 2)}
    {b : Matrix D D (ZMod 2)} {i : K} {j : D} (nz : (X * b) i j ≠ 0) :
    ∃ k, b k j ≠ 0 ∧ X i k ≠ 0 := by
  by_contra! no
  apply nz
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : b k j = 0
  · rw [hk, mul_zero]
  · rw [no k hk, zero_mul]

variable {n l : ℕ} {A B M : Matroid (Fin n)}

def Supported (A B : Matroid (Fin n)) (U : Set (Fin n)) (s : ℕ)
    (z : Finset (Fin n) → ZMod 2) :=
  ∀ S, z S ≠ 0 → S.card = s ∧ (↑S : Set (Fin n)) ⊆ U ∧ A.Indep ↑S ∧ B.Indep ↑S

abbrev Bridge (n : ℕ) := Matrix (Finset (Fin n)) (Finset (Set (Fin n))) (ZMod 2)

noncomputable def flagBd (M : Matroid (Fin n)) (l : ℕ) := cut (Flag M l) bd

theorem flag_step {V W : Finset (Set (Fin n))} (h : flagBd M l V W ≠ 0) :
    Flag M l W ∧ V ⊆ W ∧ W.card = V.card + 1 :=
  ⟨(cut_nonzero h).1, face_step (cut_nonzero h).2⟩

theorem flag_sq (M : Matroid (Fin n)) (l : ℕ) : flagBd M l * flagBd M l = 0 :=
  cut_sq _ _ (fun _ _ hw h => hw.sub (face_step h).1) bd_sq

def Carries (A B M : Matroid (Fin n)) (l : ℕ)
    (W : Finset (Set (Fin n))) (z : Finset (Fin n) → ZMod 2) :=
  (W = ∅ → z ∅ = 1) ∧ Supported A B (region W) W.card z ∧ (¬ Flag M l W → z = 0)

def LocalFill (A B M : Matroid (Fin n)) (l : ℕ) :=
  ∀ (F : Set (Fin n)) (s : ℕ), 2*s + height M F < 2*l →
    ∀ z, bd *ᵥ z = 0 → Supported A B Fᶜ s z →
    ∃ w, bd *ᵥ w = z ∧ Supported A B Fᶜ (s+1) w

private theorem make_column (supply : LocalFill A B M l)
    (W : Finset (Set (Fin n))) (X : Bridge n)
    (prev : ∀ V, flagBd M l V W ≠ 0 → Carries A B M l V (column X V))
    (cyc : bd *ᵥ column (X * flagBd M l) W = 0) :
    ∃ w, Carries A B M l W w ∧ bd *ᵥ w = column (X * flagBd M l) W := by
  by_cases valid : Flag M l W
  · by_cases ne : W.Nonempty
    · obtain ⟨F,_,eq,bound⟩ := valid.least ne
      have pos := Finset.card_pos.mpr ne
      have supp : Supported A B Fᶜ (W.card-1) (column (X * flagBd M l) W) := by
        intro S hs
        obtain ⟨V,hv,hx⟩ := product_term hs
        obtain ⟨_,sub,len⟩ := flag_step hv
        obtain ⟨hsize,hsite,ha,hb⟩ := (prev V hv).2.1 S hx
        rw [← eq]
        exact ⟨by omega,hsite.trans (region_sub sub),ha,hb⟩
      obtain ⟨w,hw,sw⟩ := supply F (W.card-1) (by omega) _ cyc supp
      rw [Nat.sub_add_cancel pos, ← eq] at sw
      exact ⟨w,⟨fun e => (ne.ne_empty e).elim,sw,fun h => (h valid).elim⟩, hw⟩
    · have e := Finset.not_nonempty_iff_eq_empty.mp ne
      subst W
      let w := fun S : Finset (Fin n) => if S = ∅ then (1 : ZMod 2) else 0
      refine ⟨w,⟨fun _ => by simp [w],?_,fun h => (h valid).elim⟩,?_⟩
      · intro S hs
        have : S = ∅ := by simpa [w] using hs
        subst S
        simp
      · funext S
        rw [bd_mulVec]
        have h0 : column (X * flagBd M l) ∅ S = 0 := by
          by_contra h
          obtain ⟨V,hv,_⟩ := product_term h
          have ht := (flag_step hv).2.2
          simp at ht
        rw [h0]
        exact Finset.sum_eq_zero fun i _ => by simp [w]
  · refine ⟨0,⟨fun e => ?_,fun S hs => False.elim (hs rfl),fun _ => rfl⟩,?_⟩
    · subst W
      simp [Flag] at valid
    · rw [Matrix.mulVec_zero]
      symm
      funext S
      by_contra h
      obtain ⟨V,hv,_⟩ := product_term h
      exact valid (flag_step hv).1

theorem build_map (supply : LocalFill A B M l) :
    ∃ H : Bridge n, (∀ W, Carries A B M l W (column H W)) ∧ bd * H = H * flagBd M l := by
  have q := extend_columns bd (flagBd M l) 0 Finset.card (Carries A B M l)
    (fun _ _ h => by have := (flag_step h).2.2; omega) (flag_sq M l) (by simp)
  simp only [zero_add] at q
  exact q (make_column supply)

end Common382
