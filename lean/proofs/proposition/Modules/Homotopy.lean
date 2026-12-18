import Carrier

open Matrix
open scoped Classical

namespace Common382
variable {n l : ℕ} {A B M : Matroid (Fin n)}

private theorem supply_column (supply : LocalFill A B M l) (pos : 0 < l)
    (H : Bridge n) (ch : ∀ W, Carries A B M l W (column H W))
    (W : Finset (Set (Fin n))) (X : Bridge n)
    (prev : ∀ V, flagBd M l V W ≠ 0 →
      Supported A B (M.closure ∅)ᶜ (V.card+1) (column X V))
    (cyc : bd *ᵥ column (H + X * flagBd M l) W = 0) :
    ∃ w, Supported A B (M.closure ∅)ᶜ (W.card+1) w ∧
      bd *ᵥ w = column (H + X * flagBd M l) W := by
  by_cases hw : Flag M l W
  · have zero : height M (M.closure ∅) = 0 := by simp [height, M.eRk_closure_eq]
    have len := hw.short pos
    have bound : 2*W.card + height M (M.closure ∅) < 2*l := by omega
    have valid : Supported A B (M.closure ∅)ᶜ W.card (column (H + X * flagBd M l) W) := by
      intro S hs
      by_cases hh : H S W = 0
      · change H S W + (X * flagBd M l) S W ≠ 0 at hs
        rw [hh, zero_add] at hs
        obtain ⟨V,hv,hx⟩ := product_term hs
        rw [(flag_step hv).2.2]
        exact prev V hv S hx
      · obtain ⟨c,sub,ha,hb⟩ := (ch W).2.1 S hh
        exact ⟨c,sub.trans hw.region,ha,hb⟩
    obtain ⟨w,e,s⟩ := supply _ _ bound _ cyc valid
    exact ⟨w,s,e⟩
  · refine ⟨0,fun _ h => (h rfl).elim,?_⟩
    rw [Matrix.mulVec_zero]
    funext S
    have h : H S W = 0 := congrFun ((ch W).2.2 hw) S
    change 0 = H S W + (X * flagBd M l) S W
    rw [h,zero_add]
    by_contra ne
    obtain ⟨V,hv,_⟩ := product_term (Ne.symm ne)
    exact hw (flag_step hv).1

theorem homotopy (supply : LocalFill A B M l) (pos : 0 < l)
    (H : Bridge n) (ch : ∀ W, Carries A B M l W (column H W))
    (eq : bd * H = H * flagBd M l) :
    ∃ P : Bridge n, (∀ W, Supported A B (M.closure ∅)ᶜ (W.card+1) (column P W)) ∧
      H = bd * P + P * flagBd M l := by
  obtain ⟨P,hP,e⟩ := extend_columns bd (flagBd M l) H Finset.card
    (fun W => Supported A B (M.closure ∅)ᶜ (W.card+1))
    (fun _ _ h => by have := (flag_step h).2.2; omega) (flag_sq M l) eq
    (supply_column supply pos H ch)
  refine ⟨P,hP,?_⟩
  rw [e, add_assoc]
  have cancel (C : Bridge n) : C + C = 0 := by
    ext i j
    exact CharTwo.add_self_eq_zero _
  rw [cancel, add_zero]

end Common382
