import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin

namespace Common382
namespace TwoRank

open Set
variable {n : ℕ} {A B : Matroid (Fin n)} {V S T : Set (Fin n)} {k : ℕ}

noncomputable def rk (A : Matroid (Fin n)) (S : Set (Fin n)) : ℕ :=
  (A.eRk S).toNat

private theorem finite_rk (A : Matroid (Fin n)) (S : Set (Fin n)) :
    A.eRk S ≠ ⊤ := Matroid.eRk_ne_top_iff.mpr (A.isRkFinite_of_finite S.toFinite)

private theorem submod (A : Matroid (Fin n)) (S T : Set (Fin n)) :
    rk A (S ∩ T) + rk A (S ∪ T) ≤ rk A S + rk A T := by
  have h := ENat.toNat_le_toNat (A.eRk_inter_add_eRk_union_le S T)
    (by rw [ne_eq, ENat.add_eq_top]; exact not_or.mpr ⟨finite_rk _ _, finite_rk _ _⟩)
  rwa [ENat.toNat_add (finite_rk _ _) (finite_rk _ _),
    ENat.toNat_add (finite_rk _ _) (finite_rk _ _)] at h

private theorem step (A : Matroid (Fin n)) (x : Fin n) (S : Set (Fin n)) :
    rk A (insert x S) ≤ rk A S + 1 := by
  have h := ENat.toNat_le_toNat (A.eRk_insert_le_add_one x S)
    (by rw [ne_eq, ENat.add_eq_top]; exact not_or.mpr ⟨finite_rk _ _, by simp⟩)
  rwa [ENat.toNat_add (finite_rk _ _) (by simp), ENat.toNat_one] at h

def Good (A B : Matroid (Fin n)) (k : ℕ) (V : Set (Fin n)) : Prop :=
  ∀ S ⊆ V, k ≤ rk A S + rk B (V \ S)

def Tight (A B : Matroid (Fin n)) (k : ℕ) (V S : Set (Fin n)) : Prop :=
  S ⊆ V ∧ rk A S + rk B (V \ S) = k

theorem swap (h : Good A B k V) : Good B A k V := by
  intro S hs
  have le := h (V \ S) sdiff_subset
  rw [sdiff_sdiff_right_self, inter_eq_self_of_subset_right hs, add_comm] at le
  exact le

/-- The rank of A is modular on the tight sets. -/
private theorem combine (h : Good A B k V) (s : Tight A B k V S)
    (t : Tight A B k V T) :
    Tight A B k V (S ∪ T) ∧
      rk A (S ∩ T) + rk A (S ∪ T) = rk A S + rk A T := by
  have su := union_subset s.1 t.1
  have si : S ∩ T ⊆ V := inter_subset_left.trans s.1
  have a := submod A S T
  have b := submod B (V \ S) (V \ T)
  have cu : (V \ S) ∩ (V \ T) = V \ (S ∪ T) := by ext; simp; tauto
  have ci : (V \ S) ∪ (V \ T) = V \ (S ∩ T) := by ext; simp; tauto
  rw [cu,ci] at b
  have lu := h _ su
  have li := h _ si
  have es := s.2
  have et := t.2
  exact ⟨⟨su,by omega⟩,by omega⟩

/-- If deleting x breaks the bound, either allocation of x to a minimizing
partition of the deletion must restore exactly one rank. -/
private theorem toggle (h : Good A B k V)
    (critical : ∀ x ∈ V, ¬ Good A B k (V \ {x})) (x : Fin n) (hx : x ∈ V) :
    ∃ X : Set (Fin n), x ∉ X ∧ Tight A B k V X ∧
      Tight A B k V (insert x X) ∧ rk A (insert x X) = rk A X + 1 := by
  have bad := critical x hx
  unfold Good at bad
  push Not at bad
  obtain ⟨X, sub, lt⟩ := bad
  have xv : X ⊆ V := sub.trans sdiff_subset
  have miss : x ∉ X := fun xx => (sub xx).2 rfl
  have plus : insert x X ⊆ V := insert_subset hx xv
  have e : V \ insert x X = (V \ {x}) \ X := by ext; simp; tauto
  have f : V \ X = insert x ((V \ {x}) \ X) := by
    ext y
    by_cases he : y = x
    · simp [he,hx,miss]
    · simp [he]
  have sa := step A x X
  have sb := step B x ((V \ {x}) \ X)
  rw [← f] at sb
  have lo := h X xv
  have hi := h _ plus
  rw [e] at hi
  refine ⟨X,miss,⟨xv,by omega⟩,⟨plus,?_⟩,by omega⟩
  rw [e]
  omega

/-- A maximal tight set that does not cover D omits exactly one point of D.
The change in rank at that point transfers to D by submodularity. -/
private theorem removable (h : Good A B k V)
    (critical : ∀ x ∈ V, ¬ Good A B k (V \ {x}))
    (D : Set (Fin n)) (sub : D ⊆ V) (ne : D.Nonempty) :
    ∃ e ∈ D, rk A D = rk A (D \ {e}) + 1 := by
  classical
  let P := {S : Set (Fin n) | Tight A B k V S ∧ ¬ D ⊆ S}
  have ex : P.Nonempty := by
    obtain ⟨d,hd⟩ := ne
    obtain ⟨X,miss,tight,_⟩ := toggle h critical d (sub hd)
    exact ⟨X,tight,fun le => miss (le hd)⟩
  obtain ⟨S,⟨tight,miss⟩,maxS⟩ := P.toFinite.exists_maximal ex
  obtain ⟨e,ed,es⟩ := Set.not_subset.mp miss
  obtain ⟨X,xe,tx,tx',gain⟩ := toggle h critical e (sub ed)
  have xs : X ⊆ S := by
    have gap : ¬ D ⊆ S ∪ X := fun ds => (ds ed).elim es xe
    have back : S ∪ X ⊆ S := maxS ⟨(combine h tight tx).1,gap⟩ subset_union_left
    exact subset_union_right.trans back
  obtain ⟨plus,modular⟩ := combine h tight tx'
  have cover : D ⊆ S ∪ insert e X := by
    by_contra bad
    have back : S ∪ insert e X ⊆ S := maxS ⟨plus,bad⟩ subset_union_left
    exact es (back (Or.inr (mem_insert _ _)))
  have ix : S ∩ insert e X = X := by
    refine Subset.antisymm ?_ (subset_inter xs (subset_insert _ _))
    intro u hu
    rcases hu.2 with rfl|hu'
    · exact (es hu.1).elim
    · exact hu'
  have ux : S ∪ insert e X = insert e S := by
    rw [union_insert,union_eq_self_of_subset_right xs]
  rw [ix,ux] at modular
  rw [ux] at cover
  have id : S ∩ D = D \ {e} := by
    refine Subset.antisymm (fun _ hu => ⟨hu.2,fun he => es (he ▸ hu.1)⟩) ?_
    intro u hu
    exact ⟨(cover hu.1).resolve_left hu.2,hu.1⟩
  have ud : S ∪ D = insert e S :=
    Subset.antisymm (union_subset (subset_insert _ _) cover)
      (insert_subset (Or.inr ed) subset_union_left)
  have sm := submod A S D
  rw [id,ud] at sm
  have cap := step A e (D \ {e})
  rw [insert_sdiff_singleton,insert_eq_of_mem ed] at cap
  exact ⟨e,ed,by omega⟩

private theorem full_rank (h : Good A B k V)
    (critical : ∀ x ∈ V, ¬ Good A B k (V \ {x})) : rk A V = V.ncard := by
  classical
  by_contra bad
  let P := {D : Set (Fin n) | D ⊆ V ∧ rk A D ≠ D.ncard}
  obtain ⟨D,⟨sub,fail⟩,minD⟩ := P.toFinite.exists_minimal
    (show P.Nonempty from ⟨V,Subset.rfl,bad⟩)
  have ne : D.Nonempty := by
    by_contra miss
    rw [not_nonempty_iff_eq_empty.mp miss] at fail
    simp [rk] at fail
  obtain ⟨e,ed,eq⟩ := removable h critical D sub ne
  have small : rk A (D \ {e}) = (D \ {e}).ncard := by
    by_contra neq
    have back : D ⊆ D \ {e} := minD ⟨sdiff_subset.trans sub,neq⟩ sdiff_subset
    exact (back ed).2 rfl
  exact fail (eq.trans ((congrArg (· + 1) small).trans (ncard_sdiff_singleton_add_one ed)))

private theorem independent (A : Matroid (Fin n)) (V : Set (Fin n))
    (sub : V ⊆ A.E) (h : rk A V = V.ncard) : A.Indep V := by
  have fin : V.Finite := (Set.toFinite A.E).subset sub
  apply (Matroid.indep_iff_eRk_eq_encard_of_finite fin).mpr
  change (A.eRk V).toNat = V.encard.toNat at h
  have eq := congrArg (fun k : ℕ => (k : ℕ∞)) h
  simpa only [ENat.natCast_toNat (finite_rk A V), ENat.natCast_toNat fin.encard_lt_top.ne]
    using eq

end TwoRank

open TwoRank

/-- The lower-bound direction of the two-matroid intersection formula. -/
theorem two_rank {n : ℕ} (A B : Matroid (Fin n)) (ha : A.E = Set.univ)
    (hb : B.E = Set.univ) (U : Set (Fin n)) (k : ℕ)
    (hk : ∀ S : Set (Fin n), S ⊆ U → k ≤ (A.eRk S).toNat + (B.eRk (U \ S)).toNat) :
    ∃ J : Set (Fin n), J ⊆ U ∧ A.Indep J ∧ B.Indep J ∧ k ≤ J.ncard := by
  classical
  let P := {V : Set (Fin n) | V ⊆ U ∧ Good A B k V}
  obtain ⟨V,⟨sub,h⟩,minV⟩ := P.toFinite.exists_minimal
    (show P.Nonempty from ⟨U,Set.Subset.rfl,hk⟩)
  have critical : ∀ x ∈ V, ¬ Good A B k (V \ {x}) := by
    intro x hx good
    have back : V ⊆ V \ {x} :=
      minV ⟨Set.sdiff_subset.trans sub,good⟩ Set.sdiff_subset
    exact (back hx).2 rfl
  have full := full_rank h critical
  have other := full_rank (swap h) (fun x hx good => critical x hx (swap good))
  have inA : V ⊆ A.E := by rw [ha]; exact Set.subset_univ _
  have inB : V ⊆ B.E := by rw [hb]; exact Set.subset_univ _
  refine ⟨V,sub,independent A V inA full,independent B V inB other,?_⟩
  have bound := h V Set.Subset.rfl
  rw [full] at bound
  simpa [rk] using bound

/-- Fix the third part of the partition, then apply the two-matroid bound
on its complement. -/
theorem restricted_rank {n l : ℕ} (M : Fin 3 → Matroid (Fin n))
    (hE : ∀ i, (M i).E = Set.univ)
    (h : ∀ f : Fin n → Fin 3, 2 * l ≤ ∑ i, ((M i).eRk {x | f x = i}).toNat)
    (F : Set (Fin n)) :
    ∃ J : Set (Fin n), J ⊆ Fᶜ ∧ (M 0).Indep J ∧ (M 1).Indep J ∧
      2 * l ≤ J.ncard + ((M 2).eRk F).toNat := by
  classical
  let k := 2 * l - ((M 2).eRk F).toNat
  have good (S : Set (Fin n)) (hs : S ⊆ Fᶜ) :
      k ≤ ((M 0).eRk S).toNat + ((M 1).eRk (Fᶜ \ S)).toNat := by
    let f : Fin n → Fin 3 := fun x => if x ∈ F then 2 else if x ∈ S then 0 else 1
    have zero : {x | f x = 0} = S := by
      ext x
      by_cases hx : x ∈ S
      · have no : x ∉ F := hs hx
        simp [f,hx,no]
      · by_cases hF : x ∈ F <;> simp [f,hx,hF]
    have one : {x | f x = 1} = Fᶜ \ S := by
      ext x
      by_cases hF : x ∈ F <;> by_cases hS : x ∈ S <;> simp [f,hF,hS]
    have two : {x | f x = 2} = F := by
      ext x
      by_cases hF : x ∈ F <;> by_cases hS : x ∈ S <;> simp [f,hF,hS]
    have all := h f
    rw [Fin.sum_univ_three,zero,one,two] at all
    unfold k
    omega
  obtain ⟨J,sub,i,j,size⟩ := two_rank (M 0) (M 1) (hE 0) (hE 1) Fᶜ k good
  unfold k at size
  exact ⟨J,sub,i,j,by omega⟩

end Common382
