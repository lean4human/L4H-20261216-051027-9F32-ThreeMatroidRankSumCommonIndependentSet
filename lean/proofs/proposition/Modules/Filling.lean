import Chains
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Rank.ENat

namespace Common382

open Matrix Set

namespace Filling

variable {n : ℕ} {U J : Set (Fin n)} {v : Fin n}
  {A B : Matroid (Fin n)} {s : ℕ} {z : Finset (Fin n) → ZMod 2}

def Supported (A B : Matroid (Fin n)) (U : Set (Fin n)) (s : ℕ)
    (z : Finset (Fin n) → ZMod 2) : Prop :=
  ∀ S, z S ≠ 0 → S.card = s ∧ (↑S : Set (Fin n)) ⊆ U ∧ A.Indep ↑S ∧ B.Indep ↑S

def Fills (U : Set (Fin n)) : Prop :=
  ∀ (A B : Matroid (Fin n)) (J : Set (Fin n)), J ⊆ U → A.Indep J → B.Indep J →
    ∀ s : ℕ, 2*s < J.ncard → ∀ z : Finset (Fin n) → ZMod 2,
      bd *ᵥ z = 0 → Supported A B U s z →
      ∃ w : Finset (Fin n) → ZMod 2, bd *ᵥ w = z ∧ Supported A B U (s+1) w

/-- Extend the new vertex to a basis and then remove it, losing at most
one element relative to the original independent set. -/
private theorem retain (hj : A.Indep J) (hv : A.IsNonloop v) :
    ∃ K ⊆ J, (A.contract {v}).Indep K ∧ J.ncard ≤ K.ncard + 1 := by
  obtain ⟨T,basis,mem⟩ := hv.indep.subset_isBasis'_of_subset
    (show ({v} : Set (Fin n)) ⊆ insert v J by simp)
  have old : v ∈ T := mem (by simp)
  refine ⟨T \ {v}, ?_, hv.contractElem_indep_iff.mpr ⟨by simp,?_⟩, ?_⟩
  · intro x hx
    exact (Set.mem_insert_iff.mp (basis.subset hx.1)).resolve_left hx.2
  · rw [insert_sdiff_singleton, insert_eq_of_mem old]
    exact basis.indep
  · rw [ncard_sdiff_singleton_add_one old, ncard_def, ncard_def]
    apply ENat.toNat_le_toNat _ T.toFinite.encard_lt_top.ne
    rw [← basis.eRk_eq_encard, ← hj.eRk_eq_encard]
    exact A.eRk_mono (subset_insert v J)

private theorem retain_both (sub : J ⊆ U) (miss : v ∉ J)
    (hA : A.Indep J) (hB : B.Indep J) (hvA : A.IsNonloop v) (hvB : B.IsNonloop v) :
    ∃ K ⊆ U \ {v}, (A.contract {v}).Indep K ∧ (B.contract {v}).Indep K ∧ J.ncard ≤ K.ncard + 2 := by
  obtain ⟨P,hP,a,p⟩ := retain hA hvA
  obtain ⟨Q,hQ,b,q⟩ := retain hB hvB
  refine ⟨P ∩ Q,?_,a.subset inter_subset_left,b.subset inter_subset_right,?_⟩
  · intro x hx
    have xj := hP hx.1
    exact ⟨sub xj, fun eq => miss ((Set.mem_singleton_iff.mp eq) ▸ xj)⟩
  · have := ncard_union_add_ncard_inter P Q
    have := ncard_le_ncard (union_subset hP hQ)
    omega

/-- Keep the faces containing the chosen vertex and remove it from each. -/
def strip (v : Fin n) (z : Finset (Fin n) → ZMod 2) (S : Finset (Fin n)) : ZMod 2 :=
  if v ∈ S then 0 else z (insert v S)

private theorem strip_cycle (v : Fin n) (cyc : bd *ᵥ z = 0) : bd *ᵥ strip v z = 0 := by
  funext S
  rw [bd_mulVec]
  by_cases h : v ∈ S
  · exact Finset.sum_eq_zero fun x _ => by simp [strip,h]
  have eq := congrFun cyc (insert v S)
  rw [bd_mulVec] at eq
  refine Eq.trans ?_ eq
  have sub : (insert v S)ᶜ ⊆ Sᶜ := by
    intro x hx
    exact Finset.mem_compl.mpr (fun hxS =>
      Finset.mem_compl.mp hx (Finset.mem_insert_of_mem hxS))
  rw [← Finset.sum_subset sub (f := fun x => strip v z (insert x S)) ?_]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have ne : x ≠ v := fun e => Finset.mem_compl.mp hx (e ▸ Finset.mem_insert_self _ _)
    simp [strip,h,ne.symm,Finset.insert_comm]
  · intro x hx hno
    have eqx : x = v := by
      simp only [Finset.mem_compl, Finset.mem_insert, not_not] at hno hx
      exact hno.resolve_right hx
    simp [strip,eqx]

private theorem strip_mem (supp : Supported A B U s z) {S : Finset (Fin n)}
    (hz : strip v z S ≠ 0) :
    S.card + 1 = s ∧ (↑S : Set (Fin n)) ⊆ U \ {v} ∧
      A.Indep (insert v ↑S) ∧ B.Indep (insert v ↑S) := by
  have miss : v ∉ S := fun e => hz (by simp [strip,e])
  rw [strip,ite_eq_right miss] at hz
  obtain ⟨eq,sub,ai,bi⟩ := supp _ hz
  rw [Finset.card_insert_of_notMem miss] at eq
  rw [Finset.coe_insert] at sub ai bi
  refine ⟨eq,?_,ai,bi⟩
  intro x hx
  exact ⟨sub (Or.inr hx),fun e => miss ((Set.mem_singleton_iff.mp e) ▸ hx)⟩

def LinkSupport (A B : Matroid (Fin n)) (U : Set (Fin n)) (s : ℕ) (v : Fin n)
    (w : Finset (Fin n) → ZMod 2) : Prop :=
  ∀ S, w S ≠ 0 → S.card = s ∧ (↑S : Set (Fin n)) ⊆ U \ {v} ∧
    A.Indep (insert v ↑S) ∧ B.Indep (insert v ↑S)

private theorem strip_fill (smaller : Fills (U \ {v})) (sub : J ⊆ U) (miss : v ∉ J)
    (hA : A.Indep J) (hB : B.Indep J) (size : 2*s < J.ncard) (cyc : bd *ᵥ z = 0)
    (supp : Supported A B U s z) :
    ∃ w, bd *ᵥ w = strip v z ∧ LinkSupport A B U s v w := by
  by_cases zero : strip v z = 0
  · refine ⟨0, by simp [zero],?_⟩
    intro S hS
    exact (hS rfl).elim
  obtain ⟨S,hS⟩ := Function.ne_iff.mp zero
  obtain ⟨card,_,ai,bi⟩ := strip_mem supp hS
  have a := ai.isNonloop_of_mem (mem_insert v (↑S : Set (Fin n)))
  have b := bi.isNonloop_of_mem (mem_insert v (↑S : Set (Fin n)))
  obtain ⟨K,sk,ak,bk,bound⟩ := retain_both sub miss hA hB a b
  have top : Supported (A.contract {v}) (B.contract {v}) (U \ {v}) (s-1) (strip v z) := by
    intro T ht
    obtain ⟨eq,st,at',bt⟩ := strip_mem supp ht
    have hv : v ∉ (↑T : Set (Fin n)) := fun e => (st e).2 rfl
    exact ⟨by omega,st,a.contractElem_indep_iff.mpr ⟨hv,at'⟩,
      b.contractElem_indep_iff.mpr ⟨hv,bt⟩⟩
  obtain ⟨w,eq,good⟩ := smaller _ _ K sk ak bk (s-1) (by omega) _ (strip_cycle v cyc) top
  refine ⟨w,eq,?_⟩
  intro T ht
  obtain ⟨ct,st,at',bt⟩ := good _ ht
  exact ⟨by omega,st,(a.contractElem_indep_iff.mp at').2,(b.contractElem_indep_iff.mp bt).2⟩

private theorem raise_support (hv : v ∈ U) {w : Finset (Fin n) → ZMod 2}
    (good : LinkSupport A B U s v w) : Supported A B U (s+1) (cone v *ᵥ w) := by
  intro S hS
  rw [cone_mulVec] at hS
  split at hS
  · rename_i mem
    obtain ⟨eq,sub,ai,bi⟩ := good _ hS
    rw [← Finset.coe_insert, Finset.insert_erase mem] at ai bi
    have sub' := insert_subset hv (sub.trans sdiff_subset)
    rw [← Finset.coe_insert, Finset.insert_erase mem] at sub'
    exact ⟨by rw [← eq,Finset.card_erase_add_one mem],sub',ai,bi⟩
  · exact (hS rfl).elim

/-- Coning a filling in the link cancels all terms containing the vertex. -/
private theorem deleted (supp : Supported A B U s z) {w : Finset (Fin n) → ZMod 2}
    (good : LinkSupport A B U s v w) (eq : bd *ᵥ w = strip v z) :
    Supported A B (U \ {v}) s (z + bd *ᵥ (cone v *ᵥ w)) := by
  intro S hS
  have atS := congrFun (cone_bd_vec v w) S
  rw [Pi.add_apply,eq,cone_mulVec] at atS
  rw [Pi.add_apply] at hS
  by_cases mem : v ∈ S
  · have zero : w S = 0 := by
      by_contra nz
      exact ((good S nz).2.1 mem).2 rfl
    rw [ite_eq_left mem,strip,ite_eq_right (Finset.notMem_erase _ _),
      Finset.insert_erase mem,zero] at atS
    exact (hS atS).elim
  · rw [ite_eq_right mem,zero_add] at atS
    rw [atS] at hS
    by_cases zero : z S = 0
    · rw [zero,zero_add] at hS
      obtain ⟨eq,sub,ai,bi⟩ := good S hS
      exact ⟨eq,sub,ai.subset (subset_insert _ _),bi.subset (subset_insert _ _)⟩
    obtain ⟨ct,sub,ai,bi⟩ := supp S zero
    refine ⟨ct,?_,ai,bi⟩
    intro x hx
    exact ⟨sub hx,fun he => mem ((Set.mem_singleton_iff.mp he) ▸ hx)⟩

private theorem fill_simplex (hA : A.Indep U) (hB : B.Indep U) (size : 2*s < U.ncard)
    (cyc : bd *ᵥ z = 0) (supp : Supported A B U s z) :
    ∃ w, bd *ᵥ w = z ∧ Supported A B U (s+1) w := by
  obtain ⟨v,hv⟩ := (ncard_pos U.toFinite).mp (by omega)
  refine ⟨cone v *ᵥ z,?_,?_⟩
  · simpa [cyc] using cone_bd_vec v z
  intro S nz
  rw [cone_mulVec] at nz
  split at nz
  · rename_i mem
    obtain ⟨ct,sub,_,_⟩ := supp _ nz
    have sub' := insert_subset hv sub
    rw [← Finset.coe_insert,Finset.insert_erase mem] at sub'
    exact ⟨by rw [← ct,Finset.card_erase_add_one mem],sub',hA.subset sub',hB.subset sub'⟩
  · exact (nz rfl).elim

theorem all_fills (U : Set (Fin n)) : Fills U := by
  induction U using WellFounded.induction (measure fun T : Set (Fin n) => T.ncard).wf with
  | h U ih =>
    intro A B J sub hA hB s size z cyc supp
    by_cases same : U ⊆ J
    · have eq := Subset.antisymm same sub
      subst J
      exact fill_simplex hA hB size cyc supp
    obtain ⟨v,hv,miss⟩ := Set.not_subset.mp same
    have smaller : Fills (U \ {v}) := by
      apply ih
      change (U \ {v}).ncard < U.ncard
      have := ncard_sdiff_singleton_add_one hv
      omega
    have keep : J ⊆ U \ {v} := fun _ hx =>
      ⟨sub hx,fun he => miss ((Set.mem_singleton_iff.mp he) ▸ hx)⟩
    obtain ⟨w,eq,good⟩ := strip_fill smaller sub miss hA hB size cyc supp
    have cycle : bd *ᵥ (z + bd *ᵥ (cone v *ᵥ w)) = 0 := by
      rw [mulVec_add,cyc,mulVec_mulVec,bd_sq,zero_mulVec,zero_add]
    obtain ⟨u,hu,us⟩ := smaller A B J keep hA hB s size _ cycle (deleted supp good eq)
    refine ⟨u + cone v *ᵥ w,?_,?_⟩
    · rw [mulVec_add,hu,add_assoc]
      funext S
      rw [Pi.add_apply,Pi.add_apply,CharTwo.add_self_eq_zero,add_zero]
    intro S nz
    by_cases zero : u S = 0
    · rw [Pi.add_apply,zero,zero_add] at nz
      exact raise_support hv good S nz
    obtain ⟨ct,sub',ai,bi⟩ := us S zero
    exact ⟨ct,sub'.trans sdiff_subset,ai,bi⟩

end Filling

theorem fill {n : ℕ} (A B : Matroid (Fin n)) (U J : Set (Fin n)) (sub : J ⊆ U)
    (hA : A.Indep J) (hB : B.Indep J) (s : ℕ) (size : 2*s < J.ncard)
    (z : Finset (Fin n) → ZMod 2) (cyc : bd *ᵥ z = 0)
    (supp : ∀ S, z S ≠ 0 → S.card = s ∧ (↑S : Set (Fin n)) ⊆ U ∧ A.Indep ↑S ∧ B.Indep ↑S) :
    ∃ w : Finset (Fin n) → ZMod 2, bd *ᵥ w = z ∧
      ∀ S, w S ≠ 0 → S.card = s+1 ∧ (↑S : Set (Fin n)) ⊆ U ∧ A.Indep ↑S ∧ B.Indep ↑S :=
  Filling.all_fills U A B J sub hA hB s size z cyc supp

end Common382
