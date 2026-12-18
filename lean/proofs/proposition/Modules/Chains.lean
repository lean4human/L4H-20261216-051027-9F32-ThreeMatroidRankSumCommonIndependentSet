import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Powerset

namespace Common382

open Matrix

variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable def bd : Matrix (Finset α) (Finset α) (ZMod 2) :=
  Matrix.of fun S T => ∑ x ∈ T, if T.erase x = S then 1 else 0

noncomputable def cone (v : α) : Matrix (Finset α) (Finset α) (ZMod 2) :=
  Matrix.of fun S T => if v ∈ S ∧ S.erase v = T then 1 else 0

omit [Fintype α] in
theorem cone_support {v : α} {W T : Finset α} (h : cone v W T ≠ 0) :
    v ∉ T ∧ W = insert v T := by
  have hv : v ∈ W ∧ W.erase v = T := by simpa [cone] using h
  rw [← hv.2]
  exact ⟨Finset.notMem_erase _ _, (Finset.insert_erase hv.1).symm⟩

theorem cone_mulVec (v : α) (z : Finset α → ZMod 2) (S : Finset α) :
    (cone v *ᵥ z) S = if v ∈ S then z (S.erase v) else 0 := by
  by_cases h : v ∈ S <;> simp [mulVec,dotProduct,cone,h]

theorem bd_mulVec (z : Finset α → ZMod 2) (S : Finset α) :
    (bd *ᵥ z) S = ∑ x ∈ Sᶜ, z (insert x S) := by
  change (∑ T : Finset α, (∑ x ∈ T, if T.erase x = S then (1 : ZMod 2) else 0) * z T) = _
  simp_rw [Finset.sum_mul]
  have swap (T : Finset α) :
      (∑ x ∈ T, (if T.erase x = S then (1 : ZMod 2) else 0) * z T) =
      ∑ x : α, if x ∈ T ∧ T.erase x = S then z T else 0 := by
    simp only [ite_and,← Finset.sum_filter,ite_mul,one_mul,zero_mul]
    simp
  simp_rw [swap]
  rw [Finset.sum_comm]
  have fix (x : α) (T : Finset α) :
      (x ∈ T ∧ T.erase x = S) ↔ (x ∉ S ∧ insert x S = T) := by
    constructor
    · rintro ⟨mem,rfl⟩
      exact ⟨Finset.notMem_erase _ _,Finset.insert_erase mem⟩
    · rintro ⟨mem,rfl⟩
      exact ⟨Finset.mem_insert_self _ _,Finset.erase_insert mem⟩
  have eq : Sᶜ = Finset.univ.filter (fun x => x ∉ S) := by ext; simp
  rw [eq,Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases mem : x ∈ S <;> simp [fix,mem]

theorem sum_bd (f : Finset α → ZMod 2) (T : Finset α) :
    (∑ S, f S * bd S T) = ∑ x ∈ T, f (T.erase x) := by
  simp only [bd,of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

theorem bd_sq : (bd (α := α)) * bd = 0 := by
  ext S T
  rw [Matrix.mul_apply,sum_bd]
  let f : α × α → ZMod 2 := fun p =>
    if p.1 ≠ p.2 ∧ (T.erase p.1).erase p.2 = S then 1 else 0
  have eq : (∑ x ∈ T, bd S (T.erase x)) = ∑ p ∈ T ×ˢ T, f p := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : T.erase x = T.filter (fun y => x ≠ y) := by ext; simp [ne_comm,and_comm]
    change (∑ y ∈ T.erase x, if (T.erase x).erase y = S then (1 : ZMod 2) else 0) = _
    simp only [f,ite_and, ← Finset.sum_filter, ← e]
  rw [eq,Matrix.zero_apply]
  apply Finset.sum_involution (fun p _ => p.swap)
  · rintro ⟨x,y⟩ _
    have : f (y,x) = f (x,y) := by simp [f, ne_comm, Finset.erase_right_comm]
    exact (congrArg (f (x,y) + ·) this).trans (CharTwo.add_self_eq_zero _)
  · rintro ⟨x,y⟩ _ h eq
    have xy : y = x := congrArg Prod.fst eq
    simp [f,xy] at h
  · exact fun _ _ => rfl
  · exact fun p hp => Finset.mem_product.mpr (Finset.mem_product.mp hp).symm

theorem cone_bd_vec (v : α) (z : Finset α → ZMod 2) :
    (cone v *ᵥ (bd *ᵥ z)) + bd *ᵥ (cone v *ᵥ z) = z := by
  funext S
  rw [Pi.add_apply,cone_mulVec,bd_mulVec (cone v *ᵥ z) S]
  by_cases h : v ∈ S
  · rw [ite_eq_left h,bd_mulVec]
    have comp : (S.erase v)ᶜ = insert v Sᶜ := by ext; simp
    rw [comp,Finset.sum_insert (by simpa using h),Finset.insert_erase h]
    have rest : (∑ x ∈ Sᶜ, (cone v *ᵥ z) (insert x S)) =
        ∑ x ∈ Sᶜ, z (insert x (S.erase v)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have ne : x ≠ v := fun eq => (Finset.mem_compl.mp hx) (eq ▸ h)
      rw [cone_mulVec,ite_eq_left (Finset.mem_insert_of_mem h),Finset.erase_insert_of_ne ne]
    rw [rest,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  · rw [ite_eq_right h,zero_add,Finset.sum_eq_single v]
    · simp [cone_mulVec,h]
    · intro x _ ne
      simp [cone_mulVec,h,ne.symm]
    · simp [h]

theorem cone_bd (v : α) : cone v * bd + bd * cone v = 1 := by
  ext S T
  have eq := cone_bd_vec v (Pi.single T 1)
  rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.add_mulVec, Matrix.mulVec_single_one] at eq
  simpa [Matrix.one_apply,Pi.single_apply] using congrFun eq S

end Common382
