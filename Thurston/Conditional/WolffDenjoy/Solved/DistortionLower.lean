import Mathlib
import Thurston.Conditional.WolffDenjoy.Interface.Section2
open Filter Topology

namespace Thurston

open MeasuredFoliations ExtremalLength

variable {T MF : Type*} [MetricSpace T] [ProperSpace T] [MetricSpace MF] [Zero MF] [SMul ℝ MF]
  [MeasuredFoliations MF] [ExtremalLength T MF]

/-- See `DistortionLower` in Thurston/Interface/Section2.lean for the statement. -/
theorem distortion_lower : DistortionLower T MF := by
  intro x y U
  have h := kerckhoff_le (T := T) (MF := MF) y x U
  rw [dist_comm y x] at h
  -- h : ext x U ≤ exp (2 * dist x y) * ext y U
  have h2 : Real.exp (-(2 * dist x y)) * ext x U
      ≤ Real.exp (-(2 * dist x y)) * (Real.exp (2 * dist x y) * ext y U) :=
    mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
  have key : Real.exp (-(2 * dist x y)) * Real.exp (2 * dist x y) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← mul_assoc, key, one_mul] at h2
  exact h2

end Thurston
