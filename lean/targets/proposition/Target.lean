import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

def common382 {n k : ℕ} (M : Fin k → Matroid (Fin n)) (l : ℕ) : Prop :=
  ∃ X : Set (Fin n), X.ncard = l ∧ ∀ i : Fin k, (M i).Indep X

def wishpool_target_prop : Prop :=
  ∀ (n l : ℕ) (M : Fin 3 → Matroid (Fin n)), (∀ i, (M i).E = Set.univ) →
    (∀ f : Fin n → Fin 3, 2 * l ≤ ∑ i, ((M i).eRk {x | f x = i}).toNat) →
    common382 M l