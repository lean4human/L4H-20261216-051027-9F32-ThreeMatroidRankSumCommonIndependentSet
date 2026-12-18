import Target
import TwoRank
import Filling
import Intersection
import Mathlib.Tactic.FinCases

open Common382

theorem wishpool_solution : wishpool_target_prop := by
  intro n l M ground bound
  have supply : LocalFill (M 0) (M 1) (M 2) l := by
    intro F s hs z cyc supp
    obtain ⟨J,sub,hA,hB,big⟩ := restricted_rank M ground bound F
    unfold height at hs
    exact fill _ _ _ J sub hA hB s (by omega) z cyc supp
  obtain ⟨X,size,hA,hB,hM⟩ := common_of_fill (ground 2) supply
  refine ⟨X,size,?_⟩
  intro i
  fin_cases i
  · exact hA
  · exact hB
  · exact hM
