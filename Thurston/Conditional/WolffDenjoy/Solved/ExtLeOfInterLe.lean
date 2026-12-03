import Mathlib
import Thurston.Conditional.WolffDenjoy.Interface.Section2
open Filter Topology

namespace Thurston

open MeasuredFoliations ExtremalLength

variable {T MF : Type*} [MetricSpace T] [ProperSpace T] [MetricSpace MF] [Zero MF] [SMul ℝ MF]
  [MeasuredFoliations MF] [ExtremalLength T MF]

/-- See `ExtLeOfInterLe` in Thurston/Interface/Section2.lean for the statement. -/
theorem ext_le_of_inter_le : ExtLeOfInterLe T MF := by
  intro x U G B hB hle
  by_cases hU : U = 0
  · rw [hU, (ext_eq_zero x 0).2 rfl]
    exact mul_nonneg (sq_nonneg B) (ext_nonneg x G)
  · have hub : ∀ r ∈ {r : ℝ | ∃ V : MF, V ≠ 0 ∧
        r = inter U V / Real.sqrt (ext x V)}, r ≤ B * Real.sqrt (ext x G) := by
      rintro r ⟨V, hV, rfl⟩
      have hVne : ext x V ≠ 0 := fun h => hV ((ext_eq_zero x V).1 h)
      have hpos : 0 < Real.sqrt (ext x V) :=
        Real.sqrt_pos.2 (lt_of_le_of_ne (ext_nonneg x V) (Ne.symm hVne))
      have hstep : inter G V ≤ Real.sqrt (ext x G) * Real.sqrt (ext x V) := by
        calc inter G V = Real.sqrt (inter G V ^ 2) := (Real.sqrt_sq (inter_nonneg G V)).symm
          _ ≤ Real.sqrt (ext x G * ext x V) := Real.sqrt_le_sqrt (minsky x G V)
          _ = Real.sqrt (ext x G) * Real.sqrt (ext x V) := Real.sqrt_mul (ext_nonneg x G) _
      have h2 : inter U V ≤ B * (Real.sqrt (ext x G) * Real.sqrt (ext x V)) :=
        le_trans (hle V) (mul_le_mul_of_nonneg_left hstep hB)
      calc inter U V / Real.sqrt (ext x V)
          = inter U V * (Real.sqrt (ext x V))⁻¹ := div_eq_mul_inv _ _
        _ ≤ (B * (Real.sqrt (ext x G) * Real.sqrt (ext x V))) * (Real.sqrt (ext x V))⁻¹ :=
              mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 (le_of_lt hpos))
        _ = B * Real.sqrt (ext x G) := by
              field_simp
    have hsup : Real.sqrt (ext x U) ≤ B * Real.sqrt (ext x G) :=
      (duality x U hU).2 (fun r hr => hub r hr)
    have hsG : Real.sqrt (ext x G) * Real.sqrt (ext x G) = ext x G := by
      rw [← sq, Real.sq_sqrt (ext_nonneg x G)]
    have hsU : Real.sqrt (ext x U) * Real.sqrt (ext x U) = ext x U := by
      rw [← sq, Real.sq_sqrt (ext_nonneg x U)]
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg (ext x U)) hsup
    calc ext x U = Real.sqrt (ext x U) * Real.sqrt (ext x U) := hsU.symm
      _ ≤ (B * Real.sqrt (ext x G)) * (B * Real.sqrt (ext x G)) := hsq
      _ = B ^ 2 * ext x G := by
            rw [mul_mul_mul_comm, hsG, sq]

end Thurston
