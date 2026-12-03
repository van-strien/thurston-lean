import Mathlib
import Thurston.Conditional.WolffDenjoy.Interface.Section2
open Filter Topology

namespace Thurston

open MeasuredFoliations ExtremalLength

variable {T MF : Type*} [MetricSpace T] [ProperSpace T] [MetricSpace MF] [Zero MF] [SMul ℝ MF]
  [MeasuredFoliations MF] [ExtremalLength T MF]

/-- See `SqrtExtSumLe` in Thurston/Interface/Section2.lean for the statement. -/
theorem sqrt_ext_sum_le : SqrtExtSumLe T MF := by
  unfold SqrtExtSumLe
  intro x m F G hG
  -- intersection with the empty foliation is zero
  have hinter_zero : ∀ V : MF, inter (0 : MF) V = 0 := by
    intro V
    rw [← zero_smul V]
    have h := inter_smul (0 : ℝ) V V (le_refl 0)
    simpa using h
  -- each single term is bounded by the square root of the extremal length
  have hterm : ∀ (i : Fin m) (V : MF), V ≠ 0 →
      inter (F i) V / Real.sqrt (ext x V) ≤ Real.sqrt (ext x (F i)) := by
    intro i V hV
    by_cases hi : F i = 0
    · rw [hi, hinter_zero V, zero_div]
      exact Real.sqrt_nonneg _
    · exact (duality x (F i) hi).1 ⟨V, hV, rfl⟩
  by_cases hG0 : G = 0
  · subst hG0
    rw [show ext x (0 : MF) = 0 from (ext_eq_zero x 0).2 rfl, Real.sqrt_zero]
    exact Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
  · refine (duality x G hG0).2 (fun r hr => ?_)
    rcases hr with ⟨V, hV, rfl⟩
    rw [hG V, Finset.sum_div]
    exact Finset.sum_le_sum (fun i _ => hterm i V hV)

end Thurston
