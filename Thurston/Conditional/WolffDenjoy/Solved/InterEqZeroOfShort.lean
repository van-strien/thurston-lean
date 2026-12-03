import Mathlib
import Thurston.Conditional.WolffDenjoy.Interface.Section2
open Filter Topology

namespace Thurston

open MeasuredFoliations ExtremalLength

variable {T MF : Type*} [MetricSpace T] [ProperSpace T] [MetricSpace MF] [Zero MF] [SMul ℝ MF]
  [MeasuredFoliations MF] [ExtremalLength T MF]

/-- See `InterEqZeroOfShort` in Thurston/Interface/Section2.lean for the statement. -/
theorem inter_eq_zero_of_short : InterEqZeroOfShort T MF := by
  intro y U V U₀ V₀ ε hε hU hV hU0 hV0
  -- ε n is nonnegative eventually, in fact for all n
  have hεnn : ∀ n, 0 ≤ ε n := fun n => le_trans (ext_nonneg (y n) (U n)) (hU n)
  -- Minsky: inter (U n) (V n) ^ 2 ≤ ε n ^ 2
  have hsq : ∀ n, inter (U n) (V n) ^ 2 ≤ ε n ^ 2 := by
    intro n
    have h1 : inter (U n) (V n) ^ 2 ≤ ext (y n) (U n) * ext (y n) (V n) := minsky (y n) (U n) (V n)
    have h2 : ext (y n) (U n) * ext (y n) (V n) ≤ ε n * ε n := by
      apply mul_le_mul
      · exact hU n
      · exact hV n
      · exact ext_nonneg (y n) (V n)
      · exact hεnn n
    nlinarith [h1, h2, pow_two (ε n)]
  -- so inter (U n) (V n) ≤ ε n
  have hle : ∀ n, inter (U n) (V n) ≤ ε n := by
    intro n
    have h := hsq n
    have hnn := inter_nonneg (U n) (V n)
    have key : inter (U n) (V n) ≤ |ε n| := by
      nlinarith [sq_nonneg (inter (U n) (V n) - |ε n|),
        sq_nonneg (inter (U n) (V n) + |ε n|), abs_nonneg (ε n), sq_abs (ε n)]
    rwa [abs_of_nonneg (hεnn n)] at key
  -- squeeze
  have hlim1 : Tendsto (fun n => inter (U n) (V n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => inter_nonneg (U n) (V n)) hle ?_
    simpa using hε
  -- continuity gives the limit is inter U₀ V₀
  have hlim2 : Tendsto (fun n => inter (U n) (V n)) atTop (𝓝 (inter U₀ V₀)) :=
    inter_continuous.continuousAt.tendsto.comp (hU0.prodMk_nhds hV0)
  exact tendsto_nhds_unique hlim2 hlim1

end Thurston
