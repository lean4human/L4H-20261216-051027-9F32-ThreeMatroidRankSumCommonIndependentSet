import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

namespace Common382

open Matrix

/-- A null-homotopic endomorphism cannot have only the empty face on its diagonal. -/
theorem trace_obstruction {K D : Type*} [Fintype K] [Fintype D]
    (zeroFace : K) (dK : Matrix K K (ZMod 2)) (dD : Matrix D D (ZMod 2))
    (g : Matrix D K (ZMod 2)) (h P : Matrix K D (ZMod 2))
    (chain : dD * g = g * dK) (filling : h = dK * P + P * dD)
    (aug : (h * g) zeroFace zeroFace = 1)
    (avoid : ∀ i, i ≠ zeroFace → ∀ j, g j i ≠ 0 → h i j = 0) : False := by
  have lone : trace (h * g) = 1 := by
    change (∑ i, (h * g) i i) = 1
    rw [Finset.sum_eq_single zeroFace]
    · exact aug
    · intro i _ hi
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hg : g j i = 0
      · rw [hg, mul_zero]
      · rw [avoid i hi j hg, zero_mul]
    · simp
  have vanishes : trace (h * g) = 0 := by
    rw [filling, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc,
      Matrix.mul_assoc P, chain, ← Matrix.mul_assoc P, Matrix.trace_mul_comm dK,
      CharTwo.add_self_eq_zero]
  exact one_ne_zero (lone.symm.trans vanishes)

end Common382
