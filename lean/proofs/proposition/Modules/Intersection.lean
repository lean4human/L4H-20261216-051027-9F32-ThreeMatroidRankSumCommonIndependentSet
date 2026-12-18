import Homotopy
import Image
import Subdivide

open Matrix
open scoped Classical

namespace Common382

theorem common_of_fill {n l : ℕ} {A B M : Matroid (Fin n)}
    (ground : M.E = Set.univ) (supply : LocalFill A B M l) :
    ∃ X : Set (Fin n), X.ncard = l ∧ A.Indep X ∧ B.Indep X ∧ M.Indep X := by
  by_contra no
  have zero : Active A B M ∅ := by simp [Active]
  have pos : 0 < l := lt_of_le_of_lt (Nat.zero_le _) (low no zero)
  let f := fun S : Finset (Fin n) => M.closure ↑S
  have mono : Monotone f := fun _ _ h => M.closure_subset_closure (Finset.coe_subset.mpr h)
  obtain ⟨g,chain,g0,supp⟩ := subdivide f mono
  obtain ⟨H,hH,eH⟩ := build_map supply
  obtain ⟨P,hP,eP⟩ := homotopy supply pos H hH eH
  have cl (T S : Finset (Fin n)) (hs : Active A B M S) (h : bd T S ≠ 0) :
      Active A B M T := by
    have sub := Finset.coe_subset.mpr (face_step h).1
    exact ⟨sub.trans hs.1, hs.2.1.subset sub,hs.2.2.subset sub⟩
  have flag (W S) (hs : Active A B M S) (hw : g W S ≠ 0) :=
    flags_image ground hs (low no hs) (supp W S hw).2.1 (supp W S hw).2.2
  refine obstruction (Active A B M) (Flag M l) ∅ ∅ zero bd bd g H P cl
    (fun W S hs hw => (flag W S hs hw).1) ?_ chain eP g0 ((hH ∅).1 rfl) ?_ ?_
  · intro S W hs
    exact (hP W S hs).2
  · intro W hw
    exact Finset.card_eq_zero.mp ((supp W ∅ hw).1.trans rfl)
  · intro S hn hs W hw
    have ne : W.Nonempty := Finset.card_pos.mp (by
      rw [(supp W S hw).1]
      exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn))
    by_contra hx
    exact (flag W S hs hw).2 ne ((hH W).2.1 S hx).2.1

end Common382
