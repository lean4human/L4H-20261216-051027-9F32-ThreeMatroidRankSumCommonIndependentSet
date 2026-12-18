import Flags

namespace Common382

def Active {n : ℕ} (A B M : Matroid (Fin n)) (S : Finset (Fin n)) : Prop :=
  (↑S : Set (Fin n)) ⊆ (M.closure ∅)ᶜ ∧ A.Indep ↑S ∧ B.Indep ↑S

variable {n l : ℕ} {A B M : Matroid (Fin n)}

theorem low (no : ¬ ∃ X : Set (Fin n), X.ncard = l ∧
    A.Indep X ∧ B.Indep X ∧ M.Indep X)
    {S : Finset (Fin n)} (hs : Active A B M S) : height M ↑S < l := by
  by_contra! high
  obtain ⟨I,hI⟩ := M.exists_isBasis' (↑S : Set (Fin n))
  have le : l ≤ I.ncard := by
    change l ≤ I.encard.toNat
    rw [hI.encard_eq_eRk]
    exact high
  obtain ⟨X,sub,size⟩ := Set.exists_subset_card_eq le
  have within := sub.trans hI.subset
  exact no ⟨X,size,hs.2.1.subset within,hs.2.2.subset within,hI.indep.subset sub⟩

theorem flags_image (ground : M.E = Set.univ) {S : Finset (Fin n)}
    (hs : Active A B M S) (ht : height M ↑S < l)
    {W : Finset (Set (Fin n))}
    (members : ∀ F ∈ W, ∃ T : Finset (Fin n),
      T.Nonempty ∧ T ⊆ S ∧ M.closure ↑T = F)
    (ordered : ∀ F ∈ W, ∀ G ∈ W, F ≤ G ∨ G ≤ F) :
    Flag M l W ∧ (W.Nonempty → ¬ (↑S : Set (Fin n)) ⊆ region W) := by
  have meet (F : Set (Fin n)) (hf : F ∈ W) : ∃ x ∈ S, x ∈ F := by
    obtain ⟨T,⟨x,hx⟩,sub,rfl⟩ := members F hf
    have te : (↑T : Set (Fin n)) ⊆ M.E := by rw [ground]; exact Set.subset_univ _
    exact ⟨x,sub hx,M.subset_closure _ te hx⟩
  have flag : Flag M l W := by
    refine ⟨fun F hf => ?_,ordered⟩
    obtain ⟨x,hx,xf⟩ := meet F hf
    obtain ⟨T,_,sub,rfl⟩ := members F hf
    refine ⟨M.closure_closure _,?_,?_⟩
    · by_contra! bad
      have he : height M (M.closure ∅) = 0 := by simp [height]
      have le : height M (M.closure ↑T) ≤ height M (M.closure ∅) := by omega
      have eq := incl_eq (M.closure_subset_closure (Set.empty_subset (↑T : Set (Fin n))))
        (M.closure_closure _) (M.closure_closure _) le
      exact hs.1 hx (eq.symm ▸ xf)
    · have upper := height_mono M (Finset.coe_subset.mpr sub)
      rw [height, M.eRk_closure_eq]
      exact upper.trans_lt ht
  refine ⟨flag, fun ne sub => ?_⟩
  obtain ⟨F,hf,eq,_⟩ := flag.least ne
  obtain ⟨x,hx,xf⟩ := meet F hf
  rw [eq] at sub
  exact sub hx xf

end Common382
