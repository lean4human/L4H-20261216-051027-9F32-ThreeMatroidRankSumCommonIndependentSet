import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max

namespace Common382

variable {n l : ℕ} {M : Matroid (Fin n)} {F G : Set (Fin n)}

noncomputable def height (M : Matroid (Fin n)) (F : Set (Fin n)) :=
  (M.eRk F).toNat

private theorem finite_height (M : Matroid (Fin n)) (F : Set (Fin n)) :
    M.eRk F ≠ ⊤ := Matroid.eRk_ne_top_iff.mpr (M.isRkFinite_of_finite F.toFinite)

theorem height_mono (M : Matroid (Fin n)) (h : F ⊆ G) :
    height M F ≤ height M G :=
  ENat.toNat_le_toNat (M.eRk_mono h) (finite_height M G)

theorem incl_eq (h : F ⊆ G) (fe : M.closure F = F) (ge : M.closure G = G)
    (r : height M G ≤ height M F) : F = G := by
  have le : M.eRk G ≤ M.eRk F := by
    have c : ((height M G : ℕ) : ℕ∞) ≤ (height M F : ℕ∞) := by exact_mod_cast r
    simpa [height, ENat.natCast_toNat (finite_height M F),
      ENat.natCast_toNat (finite_height M G)] using c
  have e := (M.isRkFinite_of_finite F.toFinite).closure_eq_closure_of_subset_of_eRk_ge_eRk h le
  rwa [fe, ge] at e

def Flag (M : Matroid (Fin n)) (l : ℕ) (W : Finset (Set (Fin n))) :=
  (∀ F ∈ W, M.closure F = F ∧ 0 < height M F ∧ height M F < l) ∧
  (∀ F ∈ W, ∀ G ∈ W, F ⊆ G ∨ G ⊆ F)

def region (W : Finset (Set (Fin n))) : Set (Fin n) :=
  {x | ∃ F ∈ W, x ∉ F}

variable {W V : Finset (Set (Fin n))}

theorem region_sub (h : V ⊆ W) : region V ⊆ region W := by
  rintro x ⟨F,hF,hx⟩
  exact ⟨F,h hF,hx⟩

theorem Flag.sub (hw : Flag M l W) (h : V ⊆ W) : Flag M l V :=
  ⟨fun _ hi => hw.1 _ (h hi),fun _ hi _ hj => hw.2 _ (h hi) _ (h hj)⟩

theorem Flag.region (hw : Flag M l W) : Common382.region W ⊆ (M.closure ∅)ᶜ := by
  rintro x ⟨F,hF,hx⟩ h
  have incl := M.closure_subset_closure (Set.empty_subset F)
  rw [(hw.1 F hF).1] at incl
  exact hx (incl h)

theorem Flag.least (hw : Flag M l W) (ne : W.Nonempty) :
    ∃ F ∈ W, Common382.region W = Fᶜ ∧ W.card + height M F ≤ l := by
  obtain ⟨F,hF,hmin⟩ := W.exists_min_image (height M) ne
  have least (G) (hG : G ∈ W) : F ⊆ G := by
    rcases hw.2 F hF G hG with fg | gf
    · exact fg
    · exact (incl_eq gf (hw.1 _ hG).1 (hw.1 _ hF).1 (hmin _ hG)).symm.subset
  refine ⟨F,hF,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨G,hG,hx⟩ h
      exact hx (least G hG h)
    · exact fun h => ⟨F,hF,h⟩
  · have inj : Set.InjOn (height M) (↑W : Set (Set (Fin n))) := by
      intro X hx Y hy e
      rcases hw.2 X hx Y hy with xy | yx
      · exact incl_eq xy (hw.1 _ hx).1 (hw.1 _ hy).1 e.ge
      · exact (incl_eq yx (hw.1 _ hy).1 (hw.1 _ hx).1 e.le).symm
    have inc : W.image (height M) ⊆ Finset.Ico (height M F) l := by
      intro x hx
      obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Ico.mpr ⟨hmin _ hy, (hw.1 _ hy).2.2⟩
    have c := Finset.card_le_card inc
    rw [Finset.card_image_of_injOn inj, Nat.card_Ico] at c
    have lt := (hw.1 F hF).2.2
    omega

theorem Flag.short (hw : Flag M l W) (pos : 0 < l) : W.card < l := by
  by_cases ne : W.Nonempty
  · obtain ⟨F,hF,_,b⟩ := hw.least ne
    have := (hw.1 F hF).2.1
    omega
  · simpa [Finset.not_nonempty_iff_eq_empty.mp ne] using pos

end Common382
