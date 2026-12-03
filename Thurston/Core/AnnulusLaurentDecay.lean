import Mathlib

/-!
# Proposition 7.2 (`l:cylinder-mass`): Analytic estimates for annulus Laurent decay

Formalization of the four core analytic estimates in the proof of Proposition 7.2
(`l:cylinder-mass`) from S. van Strien, *The Thurston algorithm for meromorphic and rational maps*
(version 22, 3 December 2026), lines 1334–1370:

1. **Simple-pole disk integral (lines 1334–1339):**
   On a disk `D = Metric.ball z₀ r_D` containing a moving point `ξ ∈ D`, polar integration about `ξ`
   gives `∫ z in Metric.ball ξ R, ‖z - ξ‖⁻¹ ∂volume = 2 * π * R`, and hence whenever
   `‖(z - ξ) * p z‖ ≤ M_χ` on `D`,
   `∫ z in Metric.ball z₀ r_D, ‖p z‖ ∂volume ≤ 4 * π * r_D * M_χ`.
2. **Laurent tail decay (`eq:laurent`, lines 1345–1349):**
   For a `2πi`-periodic Laurent series `κ(x + iy) = ∑' ℓ : ℤ, a ℓ * exp (ℓ * (x + iy))` whose
   coefficients satisfy the buffered Cauchy bounds `‖a ℓ‖ ≤ M' * exp (-ℓ * (L + 1))` and
   `‖a (-ℓ)‖ ≤ M' * exp (-ℓ)` (`ℓ ≥ 1`), the series converges on `0 ≤ x ≤ L` with
   `‖κ(x + iy) - a 0‖ ≤ laurentConst * M' * (exp (-x) + exp (-(L - x)))`,
   where `laurentConst = 1 / (exp 1 - 1)`.
3. **Annulus and band `L¹` error (lines 1351–1359):**
   Integrating `eq:laurent` over `[0, L] × [0, 2π]` gives
   `4 * π * laurentConst * M' * (1 - exp (-L))`, uniformly in `L ≥ 0`, and controls the mass of
   `‖κ‖` on every sub-band `[u * L, v * L] × [0, 2π]` (`0 ≤ u ≤ v ≤ 1`) relative to
   `2 * π * (v - u) * L * ‖a 0‖`.
4. **Middle-third constant-mode bounds (lines 1367–1370):**
   On `[L / 3, 2 * L / 3] × [0, 2π]`, the integrated error is at most
   `4 * π * laurentConst * M * exp (-(L / 3))`, which tends to `0` as `L → ∞`. Combined with a
   lower mass bound `δ_e` on the middle third and the upper bound `2 * π * L * ‖b‖ ≤ 1`, this yields
   `(3 * δ_e / (4 * π)) / L ≤ ‖b‖ ≤ 1 / (2 * π * L)` once
   `4 * π * laurentConst * M * exp (-(L / 3)) ≤ δ_e / 2`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Thurston.Core

/-! ### Part 1: Simple-pole disk integral (lines 1334–1339) -/

private lemma lintegral_simple_pole_ball (ξ : ℂ) (R : ℝ) :
    ∫⁻ z in Metric.ball ξ R, ENNReal.ofReal ‖z - ξ‖⁻¹ = ENNReal.ofReal (2 * Real.pi * R) := by
  set g : ℂ → ℝ≥0∞ :=
    Set.indicator (Metric.ball (0 : ℂ) R) (fun z => ENNReal.ofReal ‖z‖⁻¹) with hg
  have hgm : Measurable g :=
    (ENNReal.measurable_ofReal.comp continuous_norm.measurable.inv).indicator measurableSet_ball
  have htrans : ∫⁻ z in Metric.ball ξ R, ENNReal.ofReal ‖z - ξ‖⁻¹ = ∫⁻ z, g z := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_add_right_eq_self _ ξ]
    refine lintegral_congr fun z => ?_
    simp only [hg, Set.indicator, Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
  set F : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1 • g (Complex.polarCoord.symm p) with hF
  have hsymm : Measurable (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    have h : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
        fun p => Complex.measurableEquivRealProd.symm (polarCoord.symm p) :=
      funext fun p => (Complex.measurableEquivRealProd_symm_polarCoord_symm_apply p).symm
    rw [h]
    exact Complex.measurableEquivRealProd.symm.measurable.comp continuous_polarCoord_symm.measurable
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp measurable_fst).smul (hgm.comp hsymm)
  rw [htrans, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ hFm.aemeasurable]
  have hinner : ∀ s ∈ Ioi (0 : ℝ),
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, F (s, θ) =
        (Ioo (0 : ℝ) R).indicator (fun _ => ENNReal.ofReal (2 * Real.pi)) s := by
    intro s hs
    have hspos : 0 < s := hs
    by_cases hsR : s < R
    · have hmem : s ∈ Ioo (0 : ℝ) R := ⟨hspos, hsR⟩
      rw [Set.indicator_of_mem hmem]
      have hconst : ∀ θ : ℝ, F (s, θ) = 1 := by
        intro θ
        have hball : Complex.polarCoord.symm (s, θ) ∈ Metric.ball (0 : ℂ) R := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hspos]
          exact hsR
        simp only [hF, hg, Set.indicator_of_mem hball, smul_eq_mul,
          Complex.norm_polarCoord_symm, abs_of_pos hspos]
        rw [← ENNReal.ofReal_mul (le_of_lt hspos), mul_inv_cancel₀ (ne_of_gt hspos),
          ENNReal.ofReal_one]
      simp_rw [hconst]
      rw [setLIntegral_const, one_mul, Real.volume_Ioo]
      congr 1
      ring
    · have hnotmem : s ∉ Ioo (0 : ℝ) R := fun h => hsR h.2
      rw [Set.indicator_of_notMem hnotmem]
      have hzero : ∀ θ : ℝ, F (s, θ) = 0 := by
        intro θ
        have hnotball : Complex.polarCoord.symm (s, θ) ∉ Metric.ball (0 : ℂ) R := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hspos]
          exact hsR
        simp only [hF, hg, Set.indicator_of_notMem hnotball, smul_zero]
      simp_rw [hzero]
      simp
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo]
  have hinter : Ioo (0 : ℝ) R ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) R :=
    Set.inter_eq_left.mpr fun _ hx => hx.1
  rw [hinter, setLIntegral_const, Real.volume_Ioo, sub_zero,
    ← ENNReal.ofReal_mul (by positivity)]

/-- `z ↦ ‖z - ξ‖⁻¹` is integrable on every ball `Metric.ball ξ R`. -/
theorem integrableOn_simple_pole_ball (ξ : ℂ) (R : ℝ) :
    IntegrableOn (fun z : ℂ => ‖z - ξ‖⁻¹) (Metric.ball ξ R) volume := by
  have hm : Measurable (fun z : ℂ => ‖z - ξ‖⁻¹) :=
    ((continuous_id.sub continuous_const).norm.measurable).inv
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hen : ∀ z : ℂ, ‖‖z - ξ‖⁻¹‖ₑ = ENNReal.ofReal ‖z - ξ‖⁻¹ := fun z =>
    Real.enorm_eq_ofReal (inv_nonneg.mpr (norm_nonneg _))
  simp_rw [hen]
  rw [lintegral_simple_pole_ball ξ R]
  exact ENNReal.ofReal_lt_top

/-- Polar integration of the simple-pole kernel on a ball of radius `R ≥ 0`:
`∫ z in Metric.ball ξ R, ‖z - ξ‖⁻¹ ∂volume = 2 * π * R`. -/
theorem simple_pole_ball_integral_eq (ξ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ z in Metric.ball ξ R, ‖z - ξ‖⁻¹ ∂volume = 2 * Real.pi * R := by
  have hm : Measurable (fun z : ℂ => ‖z - ξ‖⁻¹) :=
    ((continuous_id.sub continuous_const).norm.measurable).inv
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => by positivity)
    hm.aestronglyMeasurable, lintegral_simple_pole_ball ξ R,
    ENNReal.toReal_ofReal (by positivity)]

/-- **Proposition 7.2, Part 1 (lines 1334–1339):**
On a disk `D = Metric.ball z₀ r_D` containing a moving simple pole `ξ ∈ D`, if
`χ(z) = (z - ξ) * p(z)` satisfies `‖χ(z)‖ ≤ M_χ` on `D`, then
`∫ z in D, ‖p z‖ ∂volume ≤ 4 * π * r_D * M_χ`. -/
theorem simple_pole_disk_integral_le (z₀ ξ : ℂ) {r_D M_χ : ℝ}
    (hr : 0 ≤ r_D) (hM : 0 ≤ M_χ) (hξ : ξ ∈ Metric.ball z₀ r_D)
    (p : ℂ → ℂ) (hp_meas : AEStronglyMeasurable p (volume.restrict (Metric.ball z₀ r_D)))
    (hχ : ∀ z ∈ Metric.ball z₀ r_D, ‖(z - ξ) * p z‖ ≤ M_χ) :
    ∫ z in Metric.ball z₀ r_D, ‖p z‖ ∂volume ≤ 4 * Real.pi * r_D * M_χ := by
  have hsub : Metric.ball z₀ r_D ⊆ Metric.ball ξ (2 * r_D) := by
    intro z hz
    rw [Metric.mem_ball] at hz hξ ⊢
    calc dist z ξ ≤ dist z z₀ + dist z₀ ξ := dist_triangle z z₀ ξ
      _ = dist z z₀ + dist ξ z₀ := by rw [dist_comm z₀ ξ]
      _ < r_D + r_D := add_lt_add hz hξ
      _ = 2 * r_D := by ring
  have hint_big : IntegrableOn (fun z : ℂ => M_χ * ‖z - ξ‖⁻¹) (Metric.ball ξ (2 * r_D)) volume :=
    (integrableOn_simple_pole_ball ξ (2 * r_D)).const_mul M_χ
  have hint_small : IntegrableOn (fun z : ℂ => M_χ * ‖z - ξ‖⁻¹) (Metric.ball z₀ r_D) volume :=
    hint_big.mono_set hsub
  have hae_ne : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r_D)), z ≠ ξ := by
    have h0 : volume ({ξ} : Set ℂ) = 0 := measure_singleton ξ
    have h1 : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ ξ := by
      rw [ae_iff]
      simp [h0]
    exact ae_restrict_of_ae h1
  have hae_bound : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r_D)),
      ‖p z‖ ≤ M_χ * ‖z - ξ‖⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_ball, hae_ne] with z hz hne
    have hnz : ‖z - ξ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    have hmul : ‖p z‖ = ‖(z - ξ) * p z‖ * ‖z - ξ‖⁻¹ := by
      rw [norm_mul, mul_comm ‖z - ξ‖ ‖p z‖, mul_assoc, mul_inv_cancel₀ hnz, mul_one]
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (hχ z hz) (inv_nonneg.mpr (norm_nonneg _))
  have hint_p : IntegrableOn (fun z : ℂ => ‖p z‖) (Metric.ball z₀ r_D) volume := by
    refine hint_small.mono' hp_meas.norm ?_
    filter_upwards [hae_bound] with z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hz
  calc ∫ z in Metric.ball z₀ r_D, ‖p z‖ ∂volume
      ≤ ∫ z in Metric.ball z₀ r_D, M_χ * ‖z - ξ‖⁻¹ ∂volume :=
        integral_mono_ae hint_p hint_small hae_bound
    _ ≤ ∫ z in Metric.ball ξ (2 * r_D), M_χ * ‖z - ξ‖⁻¹ ∂volume :=
        setIntegral_mono_set hint_big
          (Eventually.of_forall fun _ => by positivity) hsub.eventuallyLE
    _ = M_χ * ∫ z in Metric.ball ξ (2 * r_D), ‖z - ξ‖⁻¹ ∂volume :=
        integral_const_mul M_χ _
    _ = M_χ * (2 * Real.pi * (2 * r_D)) := by
        rw [simple_pole_ball_integral_eq ξ (by linarith)]
    _ = 4 * Real.pi * r_D * M_χ := by ring

/-! ### Part 2: Laurent tail decay `eq:laurent` (lines 1345–1349) -/

/-- The sharp geometric-series constant `C₀ = 1 / (e - 1)` in `eq:laurent`. -/
noncomputable def laurentConst : ℝ := 1 / (Real.exp 1 - 1)

/-- `laurentConst` is strictly positive. -/
lemma laurentConst_pos : 0 < laurentConst := by
  unfold laurentConst
  exact one_div_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one))

private def intSplitEquiv : Unit ⊕ (ℕ ⊕ ℕ) ≃ ℤ where
  toFun
    | Sum.inl () => 0
    | Sum.inr (Sum.inl n) => ((n + 1 : ℕ) : ℤ)
    | Sum.inr (Sum.inr n) => Int.negSucc n
  invFun
    | Int.ofNat 0 => Sum.inl ()
    | Int.ofNat (n + 1) => Sum.inr (Sum.inl n)
    | Int.negSucc n => Sum.inr (Sum.inr n)
  left_inv := by
    rintro (⟨⟩ | _ | _) <;> rfl
  right_inv := by
    rintro ((_ | _) | _) <;> rfl

private lemma hasSum_exp_tail {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n : ℕ => Real.exp (-((n + 1 : ℕ) : ℝ) * (t + 1)))
      (Real.exp (-(t + 1)) / (1 - Real.exp (-(t + 1)))) := by
  set r : ℝ := Real.exp (-(t + 1))
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := by
    simpa [r] using Real.exp_lt_exp.mpr (show -(t + 1) < 0 by linarith)
  have hgeom : HasSum (fun n : ℕ => r * r ^ n) (r * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
  refine hgeom.congr_fun ?_ |> fun h => by rwa [← div_eq_mul_inv] at h
  intro n
  rw [← pow_succ', ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma exp_tail_div_le {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(t + 1)) / (1 - Real.exp (-(t + 1))) ≤ laurentConst * Real.exp (-t) := by
  have he1_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr he1_lt
  have hr_le : Real.exp (-(t + 1)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hden_le : 1 - Real.exp (-1) ≤ 1 - Real.exp (-(t + 1)) := by linarith
  have hstep : Real.exp (-(t + 1)) / (1 - Real.exp (-(t + 1))) ≤
      Real.exp (-(t + 1)) / (1 - Real.exp (-1)) :=
    div_le_div_of_nonneg_left (Real.exp_nonneg _) hden_pos hden_le
  refine le_trans hstep (le_of_eq ?_)
  unfold laurentConst
  have hexp_split : Real.exp (-(t + 1)) = Real.exp (-1) * Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he1_gt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  rw [hexp_split, Real.exp_neg]
  have hne1 : Real.exp 1 ≠ 0 := ne_of_gt he1_pos
  have hne2 : Real.exp 1 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr he1_gt)
  have hne3 : 1 - (Real.exp 1)⁻¹ ≠ 0 := by
    rw [← Real.exp_neg]
    exact ne_of_gt hden_pos
  field_simp [hne1, hne2, hne3]

private lemma norm_laurent_term (a : ℤ → ℂ) (ℓ : ℤ) (x y : ℝ) :
    ‖a ℓ * Complex.exp ((ℓ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ =
      ‖a ℓ‖ * Real.exp ((ℓ : ℝ) * x) := by
  rw [norm_mul, Complex.norm_exp]
  congr 1
  have hre : ((ℓ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)).re = (ℓ : ℝ) * x := by
    simp
  rw [hre]

private lemma tsum_int_split (f : ℤ → ℂ)
    (hpos : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)))
    (hneg : Summable (fun n : ℕ => f (Int.negSucc n))) :
    (∑' ℓ : ℤ, f ℓ) =
      f 0 + ((∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, f (Int.negSucc n))) := by
  have h0 : HasSum ((f ∘ intSplitEquiv) ∘ Sum.inl) (f 0) := hasSum_unique _
  have h1 : HasSum ((f ∘ intSplitEquiv) ∘ Sum.inr)
      ((∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, f (Int.negSucc n))) :=
    HasSum.sum (f := (f ∘ intSplitEquiv) ∘ Sum.inr) hpos.hasSum hneg.hasSum
  have hall : HasSum (f ∘ intSplitEquiv)
      (f 0 + ((∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, f (Int.negSucc n)))) :=
    HasSum.sum (f := f ∘ intSplitEquiv) h0 h1
  rw [← intSplitEquiv.tsum_eq]
  exact hall.tsum_eq

private lemma laurent_pos_term_le (a : ℤ → ℂ) {L M' x y : ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → ‖a (n : ℤ)‖ ≤ M' * Real.exp (-(n : ℝ) * (L + 1))) (n : ℕ) :
    ‖a ((n + 1 : ℕ) : ℤ) *
        Complex.exp ((((n + 1 : ℕ) : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      M' * Real.exp (-((n + 1 : ℕ) : ℝ) * (L - x + 1)) := by
  rw [norm_laurent_term, Int.cast_natCast]
  calc ‖a ((n + 1 : ℕ) : ℤ)‖ * Real.exp (((n + 1 : ℕ) : ℝ) * x)
      ≤ M' * Real.exp (-((n + 1 : ℕ) : ℝ) * (L + 1)) * Real.exp (((n + 1 : ℕ) : ℝ) * x) := by
        gcongr
        exact hpos (n + 1) (Nat.succ_pos n)
    _ = M' * Real.exp (-((n + 1 : ℕ) : ℝ) * (L - x + 1)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

private lemma laurent_neg_term_le (a : ℤ → ℂ) {M' x y : ℝ}
    (hneg : ∀ n : ℕ, 1 ≤ n → ‖a (-(n : ℤ))‖ ≤ M' * Real.exp (-(n : ℝ))) (n : ℕ) :
    ‖a (Int.negSucc n) *
        Complex.exp (((Int.negSucc n : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      M' * Real.exp (-((n + 1 : ℕ) : ℝ) * (x + 1)) := by
  have hns : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
  rw [hns, norm_laurent_term, Int.cast_neg, Int.cast_natCast]
  calc ‖a (-((n + 1 : ℕ) : ℤ))‖ * Real.exp (-((n + 1 : ℕ) : ℝ) * x)
      ≤ M' * Real.exp (-((n + 1 : ℕ) : ℝ)) * Real.exp (-((n + 1 : ℕ) : ℝ) * x) := by
        gcongr
        exact hneg (n + 1) (Nat.succ_pos n)
    _ = M' * Real.exp (-((n + 1 : ℕ) : ℝ) * (x + 1)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- Summability of the `ℤ`-indexed Laurent series on `0 ≤ x ≤ L` under the buffered Cauchy
bounds. -/
theorem laurent_summable (a : ℤ → ℂ) {L M' x y : ℝ}
    (hx0 : 0 ≤ x) (hxL : x ≤ L)
    (hpos : ∀ n : ℕ, 1 ≤ n → ‖a (n : ℤ)‖ ≤ M' * Real.exp (-(n : ℝ) * (L + 1)))
    (hneg : ∀ n : ℕ, 1 ≤ n → ‖a (-(n : ℤ))‖ ≤ M' * Real.exp (-(n : ℝ))) :
    Summable (fun ℓ : ℤ => a ℓ * Complex.exp ((ℓ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))) := by
  let f : ℤ → ℂ := fun ℓ => a ℓ * Complex.exp ((ℓ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))
  change Summable f
  have hsum_pos : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) :=
    Summable.of_norm_bounded (((hasSum_exp_tail (sub_nonneg.mpr hxL)).mul_left M').summable)
      (laurent_pos_term_le a hpos)
  have hsum_neg : Summable (fun n : ℕ => f (Int.negSucc n)) :=
    Summable.of_norm_bounded (((hasSum_exp_tail hx0).mul_left M').summable)
      (laurent_neg_term_le a hneg)
  rw [← intSplitEquiv.summable_iff]
  exact Summable.sum (f ∘ intSplitEquiv) (hasSum_unique _).summable
    (Summable.sum ((f ∘ intSplitEquiv) ∘ Sum.inr) hsum_pos hsum_neg)

/-- **Proposition 7.2, `eq:laurent` (lines 1345–1349):**
On the strip `0 ≤ x ≤ L`, the non-constant Laurent modes decay exponentially away from both ends
with the explicit constant `laurentConst = 1 / (exp 1 - 1)`. -/
theorem laurent_tail_bound (a : ℤ → ℂ) {L M' x y : ℝ}
    (hx0 : 0 ≤ x) (hxL : x ≤ L) (hM : 0 ≤ M')
    (hpos : ∀ n : ℕ, 1 ≤ n → ‖a (n : ℤ)‖ ≤ M' * Real.exp (-(n : ℝ) * (L + 1)))
    (hneg : ∀ n : ℕ, 1 ≤ n → ‖a (-(n : ℤ))‖ ≤ M' * Real.exp (-(n : ℝ))) :
    ‖(∑' ℓ : ℤ, a ℓ * Complex.exp ((ℓ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))) - a 0‖ ≤
      laurentConst * M' * (Real.exp (-x) + Real.exp (-(L - x))) := by
  let f : ℤ → ℂ := fun ℓ => a ℓ * Complex.exp ((ℓ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))
  change ‖(∑' ℓ : ℤ, f ℓ) - a 0‖ ≤ _
  have hsum_pos_maj : HasSum (fun n : ℕ => M' * Real.exp (-((n + 1 : ℕ) : ℝ) * (L - x + 1)))
      (M' * (Real.exp (-(L - x + 1)) / (1 - Real.exp (-(L - x + 1))))) :=
    (hasSum_exp_tail (sub_nonneg.mpr hxL)).mul_left M'
  have hsum_neg_maj : HasSum (fun n : ℕ => M' * Real.exp (-((n + 1 : ℕ) : ℝ) * (x + 1)))
      (M' * (Real.exp (-(x + 1)) / (1 - Real.exp (-(x + 1))))) :=
    (hasSum_exp_tail hx0).mul_left M'
  have hpos_pt := laurent_pos_term_le a (x := x) (y := y) hpos
  have hneg_pt := laurent_neg_term_le a (x := x) (y := y) hneg
  have hsum_pos_norm : Summable (fun n : ℕ => ‖f ((n + 1 : ℕ) : ℤ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpos_pt hsum_pos_maj.summable
  have hsum_neg_norm : Summable (fun n : ℕ => ‖f (Int.negSucc n)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hneg_pt hsum_neg_maj.summable
  have hsplit := tsum_int_split f hsum_pos_norm.of_norm hsum_neg_norm.of_norm
  have hf0 : f 0 = a 0 := by simp [f]
  rw [hsplit, hf0, add_sub_cancel_left]
  have hpos_bound : ‖∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)‖ ≤
      laurentConst * M' * Real.exp (-(L - x)) := by
    calc ‖∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)‖
        ≤ ∑' n : ℕ, ‖f ((n + 1 : ℕ) : ℤ)‖ := norm_tsum_le_tsum_norm hsum_pos_norm
      _ ≤ ∑' n : ℕ, M' * Real.exp (-((n + 1 : ℕ) : ℝ) * (L - x + 1)) :=
          hsum_pos_norm.tsum_le_tsum hpos_pt hsum_pos_maj.summable
      _ = M' * (Real.exp (-(L - x + 1)) / (1 - Real.exp (-(L - x + 1)))) := hsum_pos_maj.tsum_eq
      _ ≤ M' * (laurentConst * Real.exp (-(L - x))) :=
          mul_le_mul_of_nonneg_left (exp_tail_div_le (sub_nonneg.mpr hxL)) hM
      _ = laurentConst * M' * Real.exp (-(L - x)) := by ring
  have hneg_bound : ‖∑' n : ℕ, f (Int.negSucc n)‖ ≤
      laurentConst * M' * Real.exp (-x) := by
    calc ‖∑' n : ℕ, f (Int.negSucc n)‖
        ≤ ∑' n : ℕ, ‖f (Int.negSucc n)‖ := norm_tsum_le_tsum_norm hsum_neg_norm
      _ ≤ ∑' n : ℕ, M' * Real.exp (-((n + 1 : ℕ) : ℝ) * (x + 1)) :=
          hsum_neg_norm.tsum_le_tsum hneg_pt hsum_neg_maj.summable
      _ = M' * (Real.exp (-(x + 1)) / (1 - Real.exp (-(x + 1)))) := hsum_neg_maj.tsum_eq
      _ ≤ M' * (laurentConst * Real.exp (-x)) :=
          mul_le_mul_of_nonneg_left (exp_tail_div_le hx0) hM
      _ = laurentConst * M' * Real.exp (-x) := by ring
  calc ‖(∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, f (Int.negSucc n))‖
      ≤ ‖∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)‖ + ‖∑' n : ℕ, f (Int.negSucc n)‖ := norm_add_le _ _
    _ ≤ laurentConst * M' * Real.exp (-(L - x)) + laurentConst * M' * Real.exp (-x) :=
        add_le_add hpos_bound hneg_bound
    _ = laurentConst * M' * (Real.exp (-x) + Real.exp (-(L - x))) := by ring

/-! ### Part 3: Annulus and band `L¹` error (lines 1351–1359) -/

private lemma integral_exp_neg_subinterval (a b : ℝ) :
    ∫ x in a..b, Real.exp (-x) = Real.exp (-a) - Real.exp (-b) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    convert h1.neg using 1
    ring
  have hint : IntervalIntegrable (fun x => Real.exp (-x)) volume a b :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integral_exp_neg_sub_subinterval (L a b : ℝ) :
    ∫ x in a..b, Real.exp (-(L - x)) = Real.exp (-(L - b)) - Real.exp (-(L - a)) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t => Real.exp (-(L - t))) (Real.exp (-(L - x))) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => -(L - t)) 1 x := by
      have h1 : HasDerivAt (fun t : ℝ => t - L) 1 x := (hasDerivAt_id x).sub_const L
      have heq : (fun t : ℝ => -(L - t)) = (fun t : ℝ => t - L) := by
        ext t
        ring
      rwa [heq]
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(L - t))) (Real.exp (-(L - x)) * 1) x :=
      hlin.exp
    rwa [mul_one] at h2
  have hint : IntervalIntegrable (fun x => Real.exp (-(L - x))) volume a b :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

private lemma integral_exp_decay_subinterval (L a b : ℝ) :
    ∫ x in a..b, (Real.exp (-x) + Real.exp (-(L - x))) =
      (Real.exp (-a) - Real.exp (-b)) + (Real.exp (-(L - b)) - Real.exp (-(L - a))) := by
  have h1 : IntervalIntegrable (fun x => Real.exp (-x)) volume a b :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun x => Real.exp (-(L - x))) volume a b :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).intervalIntegrable a b
  rw [intervalIntegral.integral_add h1 h2, integral_exp_neg_subinterval,
    integral_exp_neg_sub_subinterval]

/-- Exact double integral of the unit exponential decay kernel over `[0, L] × [0, 2π]`:
`∫ x in 0..L, ∫ y in 0..2*π, (exp (-x) + exp (-(L - x))) = 4 * π * (1 - exp (-L))`. -/
theorem exp_decay_double_integral_eq (L : ℝ) :
    ∫ x in (0 : ℝ)..L, ∫ _y in (0 : ℝ)..(2 * Real.pi),
      (Real.exp (-x) + Real.exp (-(L - x))) =
      4 * Real.pi * (1 - Real.exp (-L)) := by
  simp_rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, integral_exp_decay_subinterval]
  simp only [neg_zero, sub_self, sub_zero, Real.exp_zero]
  ring

/-- Exact double integral of the scaled Laurent tail bound over `[0, L] × [0, 2π]`. -/
theorem laurent_annulus_integral_bound (L M' : ℝ) :
    ∫ x in (0 : ℝ)..L, ∫ _y in (0 : ℝ)..(2 * Real.pi),
      laurentConst * M' * (Real.exp (-x) + Real.exp (-(L - x))) =
      4 * Real.pi * laurentConst * M' * (1 - Real.exp (-L)) := by
  simp_rw [intervalIntegral.integral_const_mul]
  rw [exp_decay_double_integral_eq]
  ring

/-- Subinterval mass error bound: if `‖κ x y - c‖ ≤ laurentConst * M' * (e^{-x} + e^{-(L - x)})`
on `[a, b] × [0, 2π]`, then the mass of `‖κ‖` on `[a, b] × [0, 2π]` differs from
`2 * π * (b - a) * ‖c‖` by at most the integrated exponential decay over `[a, b] × [0, 2π]`. -/
theorem band_mass_error_le_subinterval {L M' a b : ℝ} (hab : a ≤ b)
    (κ : ℝ → ℝ → ℂ) (c : ℂ)
    (hy_int : ∀ x ∈ Set.Icc a b, IntervalIntegrable (fun y => ‖κ x y‖) volume 0 (2 * Real.pi))
    (hx_int : IntervalIntegrable
      (fun x => ∫ y in (0 : ℝ)..(2 * Real.pi), ‖κ x y‖) volume a b)
    (htail : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖κ x y - c‖ ≤ laurentConst * M' * (Real.exp (-x) + Real.exp (-(L - x)))) :
    |(∫ x in a..b, ∫ y in (0 : ℝ)..(2 * Real.pi), ‖κ x y‖) - 2 * Real.pi * (b - a) * ‖c‖| ≤
      2 * Real.pi * laurentConst * M' *
        ((Real.exp (-a) - Real.exp (-b)) + (Real.exp (-(L - b)) - Real.exp (-(L - a)))) := by
  set E : ℝ → ℝ := fun x => laurentConst * M' * (Real.exp (-x) + Real.exp (-(L - x)))
  have hE_cont : Continuous E :=
    continuous_const.mul
      ((Real.continuous_exp.comp continuous_neg).add
        (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg))
  have hE_int : IntervalIntegrable (fun x => 2 * Real.pi * E x) volume a b :=
    (continuous_const.mul hE_cont).intervalIntegrable a b
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hconst_int : ∫ x in a..b, (2 * Real.pi * ‖c‖) = 2 * Real.pi * (b - a) * ‖c‖ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hdiff_eq : (∫ x in a..b, ∫ y in (0 : ℝ)..(2 * Real.pi), ‖κ x y‖) -
      2 * Real.pi * (b - a) * ‖c‖ =
      ∫ x in a..b, ((∫ y in (0 : ℝ)..(2 * Real.pi), ‖κ x y‖) - 2 * Real.pi * ‖c‖) := by
    rw [← hconst_int, ← intervalIntegral.integral_sub hx_int intervalIntegrable_const]
  have hpt_upper : ∀ x ∈ Set.Icc a b,
      (∫ y in (0 : ℝ)..(2 * Real.pi), ‖κ x y‖) - 2 * Real.pi * ‖c‖ ≤ 2 * Real.pi * E x := by
    intro x hx
    have h1 : ∫ y in (0 : ℝ)..(2 * Real.pi), ‖κ x y‖ ≤
        ∫ _y in (0 : ℝ)..(2 * Real.pi), (‖c‖ + E x) := by
      refine intervalIntegral.integral_mono_on h2pi (hy_int x hx) intervalIntegrable_const ?_
      intro y hy
      have htri : ‖κ x y‖ - ‖c‖ ≤ ‖κ x y - c‖ := by
        linarith [abs_norm_sub_norm_le (κ x y) c, le_abs_self (‖κ x y‖ - ‖c‖)]
      linarith [htail x hx y hy]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    linarith
  have hpt_lower : ∀ x ∈ Set.Icc a b,
      -(2 * Real.pi * E x) ≤ (∫ y in (0 : ℝ)..(2 * Real.pi), ‖κ x y‖) - 2 * Real.pi * ‖c‖ := by
    intro x hx
    have h1 : ∫ _y in (0 : ℝ)..(2 * Real.pi), (‖c‖ - E x) ≤
        ∫ y in (0 : ℝ)..(2 * Real.pi), ‖κ x y‖ := by
      refine intervalIntegral.integral_mono_on h2pi intervalIntegrable_const (hy_int x hx) ?_
      intro y hy
      have htri : ‖c‖ - ‖κ x y‖ ≤ ‖κ x y - c‖ := by
        linarith [abs_norm_sub_norm_le (κ x y) c, neg_le_abs (‖κ x y‖ - ‖c‖)]
      linarith [htail x hx y hy]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    linarith
  have hsub_int : IntervalIntegrable
      (fun x => (∫ y in (0 : ℝ)..(2 * Real.pi), ‖κ x y‖) - 2 * Real.pi * ‖c‖) volume a b :=
    hx_int.sub intervalIntegrable_const
  have hupper := intervalIntegral.integral_mono_on hab hsub_int hE_int hpt_upper
  have hlower := intervalIntegral.integral_mono_on hab hE_int.neg hsub_int hpt_lower
  change (∫ x in a..b, -(2 * Real.pi * E x)) ≤ _ at hlower
  rw [intervalIntegral.integral_neg] at hlower
  have hrhs : ∫ x in a..b, 2 * Real.pi * E x =
      2 * Real.pi * laurentConst * M' *
        ((Real.exp (-a) - Real.exp (-b)) + (Real.exp (-(L - b)) - Real.exp (-(L - a)))) := by
    have hmul : (fun x => 2 * Real.pi * E x) =
        fun x => (2 * Real.pi * laurentConst * M') * (Real.exp (-x) + Real.exp (-(L - x))) := by
      ext x
      simp only [E]
      ring
    rw [hmul, intervalIntegral.integral_const_mul, integral_exp_decay_subinterval]
  rw [hdiff_eq, ← hrhs]
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- **Proposition 7.2, Part 2 (lines 1351–1359):**
On any fractional band `[u * L, v * L] × [0, 2π]` (`0 ≤ u ≤ v ≤ 1`), the difference between the
`‖κ‖`-mass and `2 * π * (v - u) * L * ‖c‖` is bounded by `4 * π * laurentConst * M' * (1 - e^{-L})`,
uniformly in `L ≥ 0`. -/
theorem laurent_band_mass_error_le {L M' u v : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M') (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1)
    (κ : ℝ → ℝ → ℂ) (c : ℂ)
    (hy_int : ∀ x ∈ Set.Icc (u * L) (v * L),
      IntervalIntegrable (fun y => ‖κ x y‖) volume 0 (2 * Real.pi))
    (hx_int : IntervalIntegrable
      (fun x => ∫ y in (0 : ℝ)..(2 * Real.pi), ‖κ x y‖) volume (u * L) (v * L))
    (htail : ∀ x ∈ Set.Icc (u * L) (v * L), ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖κ x y - c‖ ≤ laurentConst * M' * (Real.exp (-x) + Real.exp (-(L - x)))) :
    |(∫ x in (u * L)..(v * L), ∫ y in (0 : ℝ)..(2 * Real.pi), ‖κ x y‖) -
      2 * Real.pi * (v - u) * L * ‖c‖| ≤
      4 * Real.pi * laurentConst * M' * (1 - Real.exp (-L)) := by
  have hab : u * L ≤ v * L := mul_le_mul_of_nonneg_right huv hL
  have hstep := band_mass_error_le_subinterval hab κ c hy_int hx_int htail
  have hring : 2 * Real.pi * (v * L - u * L) * ‖c‖ = 2 * Real.pi * (v - u) * L * ‖c‖ := by ring
  rw [hring] at hstep
  refine le_trans hstep ?_
  have h1 : Real.exp (-(u * L)) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (show -(u * L) ≤ 0 by nlinarith)
  have h2 : Real.exp (-L) ≤ Real.exp (-(v * L)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : Real.exp (-(L - v * L)) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (show -(L - v * L) ≤ 0 by nlinarith)
  have h4 : Real.exp (-L) ≤ Real.exp (-(L - u * L)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hcoeff : 0 ≤ 2 * Real.pi * laurentConst * M' := by
    have hC := le_of_lt laurentConst_pos
    positivity
  have hsum : (Real.exp (-(u * L)) - Real.exp (-(v * L))) +
      (Real.exp (-(L - v * L)) - Real.exp (-(L - u * L))) ≤ 2 * (1 - Real.exp (-L)) := by
    linarith
  calc 2 * Real.pi * laurentConst * M' *
        ((Real.exp (-(u * L)) - Real.exp (-(v * L))) +
          (Real.exp (-(L - v * L)) - Real.exp (-(L - u * L))))
      ≤ 2 * Real.pi * laurentConst * M' * (2 * (1 - Real.exp (-L))) :=
        mul_le_mul_of_nonneg_left hsum hcoeff
    _ = 4 * Real.pi * laurentConst * M' * (1 - Real.exp (-L)) := by ring

/-! ### Part 4: Middle-third constant-mode bounds (lines 1367–1370) -/

/-- Integrated error on the middle third `[L / 3, 2 * L / 3] × [0, 2π]` decays exponentially:
at most `4 * π * laurentConst * M * exp (-(L / 3))`. -/
theorem middle_third_error_le {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (q : ℝ → ℝ → ℂ) (b : ℂ)
    (hy_int : ∀ x ∈ Set.Icc (L / 3) (2 * L / 3),
      IntervalIntegrable (fun y => ‖q x y‖) volume 0 (2 * Real.pi))
    (hx_int : IntervalIntegrable
      (fun x => ∫ y in (0 : ℝ)..(2 * Real.pi), ‖q x y‖) volume (L / 3) (2 * L / 3))
    (htail : ∀ x ∈ Set.Icc (L / 3) (2 * L / 3), ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖q x y - b‖ ≤ laurentConst * M * (Real.exp (-x) + Real.exp (-(L - x)))) :
    |(∫ x in (L / 3)..(2 * L / 3), ∫ y in (0 : ℝ)..(2 * Real.pi), ‖q x y‖) -
      2 * Real.pi * (L / 3) * ‖b‖| ≤
      4 * Real.pi * laurentConst * M * Real.exp (-(L / 3)) := by
  have hab : L / 3 ≤ 2 * L / 3 := by linarith
  have hstep := band_mass_error_le_subinterval hab q b hy_int hx_int htail
  have hdiff : 2 * L / 3 - L / 3 = L / 3 := by ring
  rw [hdiff] at hstep
  refine le_trans hstep ?_
  have heq1 : -(L - 2 * L / 3) = -(L / 3) := by ring
  have heq2 : -(L - L / 3) = -(2 * L / 3) := by ring
  rw [heq1, heq2]
  have hcoeff : 0 ≤ 2 * Real.pi * laurentConst * M := by
    have hC := le_of_lt laurentConst_pos
    positivity
  have hexp_nonneg : 0 ≤ Real.exp (-(2 * L / 3)) := Real.exp_nonneg _
  calc 2 * Real.pi * laurentConst * M *
        ((Real.exp (-(L / 3)) - Real.exp (-(2 * L / 3))) +
          (Real.exp (-(L / 3)) - Real.exp (-(2 * L / 3))))
      ≤ 2 * Real.pi * laurentConst * M * (2 * Real.exp (-(L / 3))) :=
        mul_le_mul_of_nonneg_left (by linarith) hcoeff
    _ = 4 * Real.pi * laurentConst * M * Real.exp (-(L / 3)) := by ring

/-- The middle-third error bound `4 * π * laurentConst * M * exp (-(L / 3))` tends to `0` as
`L → ∞`. -/
theorem tendsto_middle_third_error (M : ℝ) :
    Tendsto (fun L : ℝ => 4 * Real.pi * laurentConst * M * Real.exp (-(L / 3)))
      atTop (𝓝 0) := by
  have hlin : Tendsto (fun L : ℝ => -(L / 3)) atTop atBot := by
    have h1 : Tendsto (fun L : ℝ => L * (1 / 3 : ℝ)) atTop atTop :=
      Tendsto.atTop_mul_const (by norm_num) tendsto_id
    have h2 : Tendsto (fun L : ℝ => -(L * (1 / 3 : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp h1
    refine h2.congr fun L => by ring
  have hexp : Tendsto (fun L : ℝ => Real.exp (-(L / 3))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa using hexp.const_mul (4 * Real.pi * laurentConst * M)

/-- **Proposition 7.2, Part 3 (lines 1367–1370):**
If the middle third `[L / 3, 2 * L / 3] × [0, 2π]` carries `|q|`-mass at least `δ_e`, the
pointwise Laurent tail bound holds with constant `M ≥ 0`, the angular-average upper bound
`2 * π * L * ‖b‖ ≤ 1` holds, and `L > 0` is large enough that
`4 * π * laurentConst * M * exp (-(L / 3)) ≤ δ_e / 2`, then
`(3 * δ_e / (4 * π)) / L ≤ ‖b‖ ∧ ‖b‖ ≤ 1 / (2 * π * L)`. -/
theorem middle_third_const_mode_bounds {L M δ_e : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M)
    (q : ℝ → ℝ → ℂ) (b : ℂ)
    (hy_int : ∀ x ∈ Set.Icc (L / 3) (2 * L / 3),
      IntervalIntegrable (fun y => ‖q x y‖) volume 0 (2 * Real.pi))
    (hx_int : IntervalIntegrable
      (fun x => ∫ y in (0 : ℝ)..(2 * Real.pi), ‖q x y‖) volume (L / 3) (2 * L / 3))
    (htail : ∀ x ∈ Set.Icc (L / 3) (2 * L / 3), ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖q x y - b‖ ≤ laurentConst * M * (Real.exp (-x) + Real.exp (-(L - x))))
    (hmass : δ_e ≤ ∫ x in (L / 3)..(2 * L / 3), ∫ y in (0 : ℝ)..(2 * Real.pi), ‖q x y‖)
    (hupper : 2 * Real.pi * L * ‖b‖ ≤ 1)
    (hlarge : 4 * Real.pi * laurentConst * M * Real.exp (-(L / 3)) ≤ δ_e / 2) :
    (3 * δ_e / (4 * Real.pi)) / L ≤ ‖b‖ ∧ ‖b‖ ≤ 1 / (2 * Real.pi * L) := by
  have herr := middle_third_error_le (le_of_lt hL) hM q b hy_int hx_int htail
  have herr_pos : (∫ x in (L / 3)..(2 * L / 3), ∫ y in (0 : ℝ)..(2 * Real.pi), ‖q x y‖) -
      2 * Real.pi * (L / 3) * ‖b‖ ≤ 4 * Real.pi * laurentConst * M * Real.exp (-(L / 3)) :=
    le_trans (le_abs_self _) herr
  have hmid : δ_e / 2 ≤ 2 * Real.pi * (L / 3) * ‖b‖ := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · rw [div_le_iff₀ hL, div_le_iff₀ (show (0 : ℝ) < 4 * Real.pi by positivity)]
    linarith
  · rw [le_div_iff₀ (show (0 : ℝ) < 2 * Real.pi * L by positivity)]
    linarith

end Thurston.Core
