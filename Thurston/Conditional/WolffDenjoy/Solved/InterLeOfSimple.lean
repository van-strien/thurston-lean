import Mathlib
import Thurston.Conditional.WolffDenjoy.Interface.Section2
open Filter Topology

namespace Thurston

open MeasuredFoliations ExtremalLength

variable {T MF : Type*} [MetricSpace T] [ProperSpace T] [MetricSpace MF] [Zero MF] [SMul ℝ MF]
  [MeasuredFoliations MF] [ExtremalLength T MF]

/-- See `InterLeOfSimple` in Thurston/Interface/Section2.lean for the statement. -/
theorem inter_le_of_simple : InterLeOfSimple MF := by
  intro U G B hB hsimple V
  -- `f W = i(U, W) - B · i(G, W)` is continuous
  have hfcont : Continuous fun W : MF => inter U W - B * inter G W :=
    (inter_continuous.comp (continuous_const.prodMk continuous_id)).sub
      (continuous_const.mul (inter_continuous.comp (continuous_const.prodMk continuous_id)))
  -- the inequality holds on all scaled simple curves
  have hSle : ∀ W ∈ {W : MF | ∃ c : ℝ, 0 ≤ c ∧ ∃ α ∈ (simple : Set MF), W = c • α},
      inter U W - B * inter G W ≤ 0 := by
    rintro W ⟨c, hc, α, hα, rfl⟩
    have hα' : inter U α ≤ B * inter G α := hsimple α hα
    have hUW : inter U (c • α) = c * inter U α := by
      rw [inter_comm U (c • α), inter_smul c α U hc, inter_comm α U]
    have hGW : inter G (c • α) = c * inter G α := by
      rw [inter_comm G (c • α), inter_smul c α G hc, inter_comm α G]
    rw [hUW, hGW]
    nlinarith
  -- by density of scaled simple curves, it holds everywhere
  have hclosed : IsClosed {W : MF | inter U W - B * inter G W ≤ 0} :=
    isClosed_le hfcont continuous_const
  have hclosure : closure {W : MF | ∃ c : ℝ, 0 ≤ c ∧ ∃ α ∈ (simple : Set MF), W = c • α}
      ⊆ {W : MF | inter U W - B * inter G W ≤ 0} :=
    closure_minimal hSle hclosed
  rw [MeasuredFoliations.simple_dense.closure_eq] at hclosure
  have hV : inter U V - B * inter G V ≤ 0 := hclosure (Set.mem_univ V)
  have hV' : inter U V - B * inter G V ≤ 0 := hV
  exact sub_nonpos.mp hV

end Thurston
