import Mathlib
import Thurston.Core.HilbertQuadraticDecay

/-!
# Transport $L^1$ convergence, 3-term Hilbert decay, and uniform absolute continuity

Formalizes four analytic core components from S. van Strien, *The Thurston algorithm for
meromorphic and rational maps* (research manuscript, version 22, 3 December 2026):

1. **3-term Hilbert quadratic decay** (`lem:ep-mixed`, `thm:ep-final`):
   On Hilbert spaces `H₁, H₂`, for `J3 t a b c = ‖a‖² + e^{4t} ‖b‖² + e^{2t} ‖c‖²`, if
   `E_t = J3 t (a t) (b t) (c t)` increases to a finite limit `E` and `E_t ≤ J3 t a b c` for
   all `t ≥ 0` and finite convex combinations (or midpoints) `(a, b, c)`, then
   `e^{2s} ‖b s‖ → 0`, `e^s ‖c s‖ → 0`, and `a s → v` in `H₁` with `‖v‖² = E`.

2. **$L^2 \to L^1$ transport comparison** (`l:transport`):
   Pointwise complex norm bound and global $L^1$ error estimate in terms of $L^2$ norms,
   showing `∫ y, ‖F t y - (v y : ℂ)²‖ ∂μ → 0` when `a t → v` and `B t → 0` in `L²`.

3. **Pushforward mass ratio** (`l:transport`):
   If `E_t → E > 0` and `P_t → E`, then `P_t / E_t → 1`.

4. **Uniform modulus of absolute continuity** (`eq:omega`):
   For nonnegative integrable `S`, the modulus
   `acModulus μ S δ = sSup { ∫ y in V, S y ∂μ | MeasurableSet V ∧ μ V ≤ ENNReal.ofReal δ }`
   dominates every such set integral and satisfies `acModulus μ S δ → 0` as `δ ↓ 0`.
-/

open Filter Topology MeasureTheory

namespace Thurston.Core

/-! ### Part 1: 3-term Hilbert quadratic decay (`lem:ep-mixed`, `thm:ep-final`) -/

section ThreeTermHilbert

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The 3-term quadratic functional `J3 t a b c = ‖a‖² + e^{4t} ‖b‖² + e^{2t} ‖c‖²`. -/
noncomputable def J3 (t : ℝ) (a b : H₁) (c : H₂) : ℝ :=
  ‖a‖ ^ 2 + Real.exp (4 * t) * ‖b‖ ^ 2 + Real.exp (2 * t) * ‖c‖ ^ 2

omit [InnerProductSpace ℝ H₁] [InnerProductSpace ℝ H₂] in
/-- `J3 t` increases with `t`. -/
lemma J3_le_J3_of_le {t s : ℝ} (h : t ≤ s) (a b : H₁) (c : H₂) :
    J3 t a b c ≤ J3 s a b c := by
  unfold J3
  have h4 : Real.exp (4 * t) ≤ Real.exp (4 * s) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (2 * t) ≤ Real.exp (2 * s) := Real.exp_le_exp.mpr (by linarith)
  have hb := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖b‖)
  have hc := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖c‖)
  linarith

/-- The parallelogram identity for the 3-term quadratic functional `J3`. -/
lemma J3_parallelogram (t : ℝ) (a a' b b' : H₁) (c c' : H₂) :
    J3 t (a - a') (b - b') (c - c') =
      2 * J3 t a b c + 2 * J3 t a' b' c'
        - 4 * J3 t ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • a')
            ((1 / 2 : ℝ) • b + (1 / 2 : ℝ) • b')
            ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • c') := by
  unfold J3
  have ha := norm_sub_sq_eq_midpoint a a'
  have hb := norm_sub_sq_eq_midpoint b b'
  have hc := norm_sub_sq_eq_midpoint c c'
  linear_combination ha + Real.exp (4 * t) * hb + Real.exp (2 * t) * hc

/-- 3-term Hilbert decay (`lem:ep-mixed` / `thm:ep-final`) with minimality at midpoints only. -/
theorem ep_hilbert_decay_core [CompleteSpace H₁] (a b : ℝ → H₁) (c : ℝ → H₂) (E : ℝ)
    (hmono : ∀ s t, 0 ≤ s → s ≤ t → J3 s (a s) (b s) (c s) ≤ J3 t (a t) (b t) (c t))
    (hlim : Tendsto (fun t => J3 t (a t) (b t) (c t)) atTop (𝓝 E))
    (hmid : ∀ t s u, 0 ≤ t → 0 ≤ s → 0 ≤ u →
      J3 t (a t) (b t) (c t) ≤
        J3 t ((1 / 2 : ℝ) • a s + (1 / 2 : ℝ) • a u)
          ((1 / 2 : ℝ) • b s + (1 / 2 : ℝ) • b u)
          ((1 / 2 : ℝ) • c s + (1 / 2 : ℝ) • c u)) :
    Tendsto (fun s => Real.exp (2 * s) * ‖b s‖) atTop (𝓝 0) ∧
      Tendsto (fun s => Real.exp s * ‖c s‖) atTop (𝓝 0) ∧
      ∃ v : H₁, Tendsto a atTop (𝓝 v) ∧ ‖v‖ ^ 2 = E := by
  have hself : ∀ t s, 0 ≤ t → 0 ≤ s →
      J3 t (a t) (b t) (c t) ≤ J3 t (a s) (b s) (c s) := by
    intro t s ht hs
    have h := hmid t s s ht hs hs
    have e1 : (1 / 2 : ℝ) • a s + (1 / 2 : ℝ) • a s = a s := by rw [← add_smul]; norm_num
    have e2 : (1 / 2 : ℝ) • b s + (1 / 2 : ℝ) • b s = b s := by rw [← add_smul]; norm_num
    have e3 : (1 / 2 : ℝ) • c s + (1 / 2 : ℝ) • c s = c s := by rw [← add_smul]; norm_num
    rwa [e1, e2, e3] at h
  have hle : ∀ t, 0 ≤ t → J3 t (a t) (b t) (c t) ≤ E := fun t ht =>
    ge_of_tendsto hlim ((eventually_ge_atTop t).mono fun s hs => hmono t s ht hs)
  have hc4 : (0 : ℝ) < 1 - Real.exp (-4) := by
    have h : Real.exp (-4) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at h
    linarith
  have hc2 : (0 : ℝ) < 1 - Real.exp (-2) := by
    have h : Real.exp (-2) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at h
    linarith
  have hstep : ∀ s, 1 ≤ s →
      (1 - Real.exp (-4)) * (Real.exp (4 * s) * ‖b s‖ ^ 2) +
        (1 - Real.exp (-2)) * (Real.exp (2 * s) * ‖c s‖ ^ 2) ≤
        J3 s (a s) (b s) (c s) - J3 (s - 1) (a (s - 1)) (b (s - 1)) (c (s - 1)) := by
    intro s hs
    have h := hself (s - 1) s (by linarith) (by linarith)
    have hexp4 : Real.exp (4 * (s - 1)) = Real.exp (-4) * Real.exp (4 * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (2 * (s - 1)) = Real.exp (-2) * Real.exp (2 * s) := by
      rw [← Real.exp_add]; congr 1; ring
    unfold J3 at h ⊢
    rw [hexp4, hexp2] at h ⊢
    linarith
  have hsub : Tendsto (fun s : ℝ => s - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  have hdiff : Tendsto
      (fun s : ℝ => J3 s (a s) (b s) (c s) - J3 (s - 1) (a (s - 1)) (b (s - 1)) (c (s - 1)))
      atTop (𝓝 0) := by
    simpa using hlim.sub (hlim.comp hsub)
  have hBsq : Tendsto (fun s : ℝ => Real.exp (4 * s) * ‖b s‖ ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto
        (fun s : ℝ => (J3 s (a s) (b s) (c s) - J3 (s - 1) (a (s - 1)) (b (s - 1)) (c (s - 1)))
          / (1 - Real.exp (-4))) atTop (𝓝 0) := by
      simpa using hdiff.div_const (1 - Real.exp (-4))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Eventually.of_forall fun s => by positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      rw [le_div_iff₀ hc4]
      have h1 := hstep s hs
      have h2 : 0 ≤ (1 - Real.exp (-2)) * (Real.exp (2 * s) * ‖c s‖ ^ 2) := by positivity
      linarith
  have hCsq : Tendsto (fun s : ℝ => Real.exp (2 * s) * ‖c s‖ ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto
        (fun s : ℝ => (J3 s (a s) (b s) (c s) - J3 (s - 1) (a (s - 1)) (b (s - 1)) (c (s - 1)))
          / (1 - Real.exp (-2))) atTop (𝓝 0) := by
      simpa using hdiff.div_const (1 - Real.exp (-2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Eventually.of_forall fun s => by positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      rw [le_div_iff₀ hc2]
      have h1 := hstep s hs
      have h2 : 0 ≤ (1 - Real.exp (-4)) * (Real.exp (4 * s) * ‖b s‖ ^ 2) := by positivity
      linarith
  have hB : Tendsto (fun s : ℝ => Real.exp (2 * s) * ‖b s‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hBsq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun s => ?_
    change Real.sqrt (Real.exp (4 * s) * ‖b s‖ ^ 2) = Real.exp (2 * s) * ‖b s‖
    have h4 : Real.exp (4 * s) = Real.exp (2 * s) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h4, ← mul_pow, Real.sqrt_sq (by positivity)]
  have hC : Tendsto (fun s : ℝ => Real.exp s * ‖c s‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hCsq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun s => ?_
    change Real.sqrt (Real.exp (2 * s) * ‖c s‖ ^ 2) = Real.exp s * ‖c s‖
    have h2 : Real.exp (2 * s) = Real.exp s ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h2, ← mul_pow, Real.sqrt_sq (by positivity)]
  have hcauchy : ∀ t s u, 0 ≤ t → t ≤ s → t ≤ u →
      ‖a s - a u‖ ^ 2 ≤ 4 * (E - J3 t (a t) (b t) (c t)) := by
    intro t s u ht hs hu
    have hpar := J3_parallelogram t (a s) (a u) (b s) (b u) (c s) (c u)
    have hm := hmid t s u ht (ht.trans hs) (ht.trans hu)
    have h1 : J3 t (a s) (b s) (c s) ≤ E :=
      (J3_le_J3_of_le hs _ _ _).trans (hle s (ht.trans hs))
    have h2 : J3 t (a u) (b u) (c u) ≤ E :=
      (J3_le_J3_of_le hu _ _ _).trans (hle u (ht.trans hu))
    have h3 : ‖a s - a u‖ ^ 2 ≤ J3 t (a s - a u) (b s - b u) (c s - c u) := by
      unfold J3
      have hb0 : 0 ≤ Real.exp (4 * t) * ‖b s - b u‖ ^ 2 := by positivity
      have hc0 : 0 ≤ Real.exp (2 * t) * ‖c s - c u‖ ^ 2 := by positivity
      linarith
    linarith
  have hCS : CauchySeq a := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have h0 : Tendsto (fun t : ℝ => E - J3 t (a t) (b t) (c t)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := E)).sub hlim
    have hev : ∀ᶠ t in atTop, E - J3 t (a t) (b t) (c t) < ε ^ 2 / 4 :=
      h0.eventually (gt_mem_nhds (by positivity))
    obtain ⟨t, ht0, htε⟩ := ((eventually_ge_atTop (0 : ℝ)).and hev).exists
    refine ⟨t, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hsq := hcauchy t n t ht0 hn le_rfl
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_self_le_mul_self hε.le hcon
    nlinarith
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hCS
  refine ⟨hB, hC, v, hv, ?_⟩
  have hnorm : Tendsto (fun s : ℝ => ‖a s‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)) := hv.norm.pow 2
  have hnorm' : Tendsto (fun s : ℝ => ‖a s‖ ^ 2) atTop (𝓝 E) := by
    have h := (hlim.sub hBsq).sub hCsq
    rw [sub_zero, sub_zero] at h
    refine h.congr fun s => ?_
    unfold J3
    ring
  exact tendsto_nhds_unique hnorm hnorm'

/-- 3-term Hilbert decay (`lem:ep-mixed` / `thm:ep-final`) with minimality over the convex hull
of the triples `(a s, b s, c s)` for `s ≥ 0`. -/
theorem ep_hilbert_decay [CompleteSpace H₁] (a b : ℝ → H₁) (c : ℝ → H₂) (E : ℝ)
    (hmono : ∀ s t, 0 ≤ s → s ≤ t → J3 s (a s) (b s) (c s) ≤ J3 t (a t) (b t) (c t))
    (hlim : Tendsto (fun t => J3 t (a t) (b t) (c t)) atTop (𝓝 E))
    (hmin : ∀ t, 0 ≤ t →
      ∀ p ∈ convexHull ℝ ((fun s : ℝ => ((a s, b s, c s) : H₁ × H₁ × H₂)) '' Set.Ici 0),
        J3 t (a t) (b t) (c t) ≤ J3 t p.1 p.2.1 p.2.2) :
    Tendsto (fun s => Real.exp (2 * s) * ‖b s‖) atTop (𝓝 0) ∧
      Tendsto (fun s => Real.exp s * ‖c s‖) atTop (𝓝 0) ∧
      ∃ v : H₁, Tendsto a atTop (𝓝 v) ∧ ‖v‖ ^ 2 = E := by
  refine ep_hilbert_decay_core a b c E hmono hlim fun t s u ht hs hu => ?_
  have hs' : ((a s, b s, c s) : H₁ × H₁ × H₂) ∈
      convexHull ℝ ((fun s : ℝ => ((a s, b s, c s) : H₁ × H₁ × H₂)) '' Set.Ici 0) :=
    subset_convexHull ℝ _ ⟨s, hs, rfl⟩
  have hu' : ((a u, b u, c u) : H₁ × H₁ × H₂) ∈
      convexHull ℝ ((fun s : ℝ => ((a s, b s, c s) : H₁ × H₁ × H₂)) '' Set.Ici 0) :=
    subset_convexHull ℝ _ ⟨u, hu, rfl⟩
  have hmem := (convex_convexHull ℝ _) hs' hu' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h := hmin t ht _ hmem
  simpa using h

end ThreeTermHilbert

/-! ### Part 2: $L^2 \to L^1$ transport comparison (`l:transport`) -/

section TransportL1

/-- Pointwise complex norm bound for `F - v²` when `Re F = a² - B²` and `|Im F| ≤ 2 |a| |B|`. -/
lemma norm_sub_sq_le (F : ℂ) (a B v : ℝ)
    (hre : F.re = a ^ 2 - B ^ 2) (him : |F.im| ≤ 2 * |a| * |B|) :
    ‖F - (v : ℂ) ^ 2‖ ≤ |(a - v) * (a + v)| + B ^ 2 + 2 * |a| * |B| := by
  have hnorm : ‖F - (v : ℂ) ^ 2‖ ≤ |(F - (v : ℂ) ^ 2).re| + |(F - (v : ℂ) ^ 2).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have hre' : (F - (v : ℂ) ^ 2).re = (a - v) * (a + v) - B ^ 2 := by
    simp only [Complex.sub_re, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    linarith
  have him' : (F - (v : ℂ) ^ 2).im = F.im := by
    simp only [Complex.sub_im, sq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero, sub_zero]
  have hre_abs : |(F - (v : ℂ) ^ 2).re| ≤ |(a - v) * (a + v)| + B ^ 2 := by
    rw [hre']
    calc |(a - v) * (a + v) - B ^ 2|
        ≤ |(a - v) * (a + v)| + |B ^ 2| := abs_sub _ _
      _ = |(a - v) * (a + v)| + B ^ 2 := by rw [abs_of_nonneg (sq_nonneg B)]
  rw [him'] at hnorm
  linarith

private lemma integral_abs_mul_le_norm_mul_norm {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (f g : Lp ℝ 2 μ) :
    ∫ y, |f y * g y| ∂μ ≤ ‖f‖ * ‖g‖ := by
  have hfa : MemLp (fun y => |f y|) 2 μ := (Lp.memLp f).abs
  have hga : MemLp (fun y => |g y|) 2 μ := (Lp.memLp g).abs
  let fa : Lp ℝ 2 μ := hfa.toLp (fun y => |f y|)
  let ga : Lp ℝ 2 μ := hga.toLp (fun y => |g y|)
  have hinner : ∫ y, |f y * g y| ∂μ = inner ℝ fa ga := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfa.coeFn_toLp, hga.coeFn_toLp] with y hfy hgy
    rw [hfy, hgy, RCLike.inner_apply, conj_trivial, abs_mul, mul_comm]
  have hnf : ‖fa‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae hfa.coeFn_toLp]
    simpa only [Real.norm_eq_abs] using
      eLpNorm_norm (f := (f : Y → ℝ)) (p := 2) (μ := μ) (Lp.memLp f).aestronglyMeasurable
  have hng : ‖ga‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae hga.coeFn_toLp]
    simpa only [Real.norm_eq_abs] using
      eLpNorm_norm (f := (g : Y → ℝ)) (p := 2) (μ := μ) (Lp.memLp g).aestronglyMeasurable
  rw [hinner, ← hnf, ← hng]
  exact real_inner_le_norm fa ga

private lemma integral_sq_eq_norm_sq {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (f : Lp ℝ 2 μ) :
    ∫ y, f y ^ 2 ∂μ = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [sq]

/-- Global $L^2 \to L^1$ comparison (`l:transport`):
`∫ y, ‖F y - (v y : ℂ)²‖ ∂μ ≤ (‖a‖ + ‖v‖) * ‖a - v‖ + ‖B‖² + 2 * ‖a‖ * ‖B‖`. -/
theorem transport_L1_error_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {F : Y → ℂ} {a B v : Lp ℝ 2 μ}
    (hF : AEStronglyMeasurable F μ)
    (hre : ∀ᵐ y ∂μ, (F y).re = a y ^ 2 - B y ^ 2)
    (him : ∀ᵐ y ∂μ, |(F y).im| ≤ 2 * |a y| * |B y|) :
    ∫ y, ‖F y - (v y : ℂ) ^ 2‖ ∂μ ≤
      (‖a‖ + ‖v‖) * ‖a - v‖ + ‖B‖ ^ 2 + 2 * ‖a‖ * ‖B‖ := by
  have hint1 : Integrable (fun y => |(a - v) y * (a + v) y|) μ :=
    ((Lp.memLp (a - v)).integrable_mul (Lp.memLp (a + v))).abs
  have hint2 : Integrable (fun y => B y ^ 2) μ := by
    have hmul : Integrable (fun y => B y * B y) μ :=
      (Lp.memLp B).integrable_mul (Lp.memLp B)
    simpa only [sq] using hmul
  have hint3 : Integrable (fun y => 2 * |a y * B y|) μ :=
    (((Lp.memLp a).integrable_mul (Lp.memLp B)).abs).const_mul 2
  have hint12 : Integrable (fun y => |(a - v) y * (a + v) y| + B y ^ 2) μ :=
    hint1.add hint2
  have hrhs_int : Integrable
      (fun y => |(a - v) y * (a + v) y| + B y ^ 2 + 2 * |a y * B y|) μ :=
    hint12.add hint3
  have hle_ae : ∀ᵐ y ∂μ, ‖F y - (v y : ℂ) ^ 2‖ ≤
      |(a - v) y * (a + v) y| + B y ^ 2 + 2 * |a y * B y| := by
    filter_upwards [hre, him, Lp.coeFn_sub a v, Lp.coeFn_add a v] with y hrey himy hsub hadd
    have hpt := norm_sub_sq_le (F y) (a y) (B y) (v y) hrey himy
    rw [Pi.sub_apply] at hsub
    rw [Pi.add_apply] at hadd
    rw [hsub, hadd, abs_mul (a y) (B y), ← mul_assoc]
    exact hpt
  have hv_meas : AEStronglyMeasurable (fun y => (v y : ℂ) ^ 2) μ :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.memLp v).aestronglyMeasurable).pow 2
  have hlhs_int : Integrable (fun y => ‖F y - (v y : ℂ) ^ 2‖) μ :=
    hrhs_int.mono' (hF.sub hv_meas).norm
      (hle_ae.mono fun y hy => by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hy)
  have hmono := integral_mono_ae hlhs_int hrhs_int hle_ae
  have hsplit : ∫ y, (|(a - v) y * (a + v) y| + B y ^ 2 + 2 * |a y * B y|) ∂μ =
      (∫ y, |(a - v) y * (a + v) y| ∂μ) + (∫ y, B y ^ 2 ∂μ) +
        2 * ∫ y, |a y * B y| ∂μ := by
    rw [integral_add hint12 hint3, integral_add hint1 hint2, integral_const_mul]
  have h1 := integral_abs_mul_le_norm_mul_norm (a - v) (a + v)
  have h2 := integral_sq_eq_norm_sq B
  have h3 := integral_abs_mul_le_norm_mul_norm a B
  have hadd_norm : ‖a + v‖ ≤ ‖a‖ + ‖v‖ := norm_add_le a v
  have hprod : ‖a - v‖ * ‖a + v‖ ≤ (‖a‖ + ‖v‖) * ‖a - v‖ := by
    rw [mul_comm (‖a‖ + ‖v‖)]
    exact mul_le_mul_of_nonneg_left hadd_norm (norm_nonneg _)
  linarith

/-- Convergence of the $L^1$ transport error to `0` when `a t → v` and `B t → 0` in `L²`. -/
theorem transport_L1_tendsto_zero {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {ι : Type*} {l : Filter ι}
    {F : ι → Y → ℂ} {a B : ι → Lp ℝ 2 μ} {v : Lp ℝ 2 μ}
    (hF : ∀ᶠ t in l, AEStronglyMeasurable (F t) μ)
    (hre : ∀ᶠ t in l, ∀ᵐ y ∂μ, (F t y).re = a t y ^ 2 - B t y ^ 2)
    (him : ∀ᶠ t in l, ∀ᵐ y ∂μ, |(F t y).im| ≤ 2 * |a t y| * |B t y|)
    (ha : Tendsto a l (𝓝 v)) (hB : Tendsto B l (𝓝 0)) :
    Tendsto (fun t => ∫ y, ‖F t y - (v y : ℂ) ^ 2‖ ∂μ) l (𝓝 0) := by
  have hupper : Tendsto
      (fun t => (‖a t‖ + ‖v‖) * ‖a t - v‖ + ‖B t‖ ^ 2 + 2 * ‖a t‖ * ‖B t‖) l (𝓝 0) := by
    have hsub : Tendsto (fun t => ‖a t - v‖) l (𝓝 0) := by
      simpa using (ha.sub (tendsto_const_nhds (x := v))).norm
    have hBn : Tendsto (fun t => ‖B t‖) l (𝓝 0) := by
      simpa using hB.norm
    have h1 := ((ha.norm.add (tendsto_const_nhds (x := ‖v‖))).mul hsub).add (hBn.pow 2)
    have h2 := ((tendsto_const_nhds (x := (2 : ℝ))).mul ha.norm).mul hBn
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun t => integral_nonneg fun _ => norm_nonneg _
  · filter_upwards [hF, hre, him] with t hFt hret himt
    exact transport_L1_error_le hFt hret himt

end TransportL1

/-! ### Part 3: Pushforward mass ratio (`l:transport`) -/

section PushforwardRatio

/-- If `E_t → E > 0` and `P t → E`, then `P t / E_t → 1`. -/
theorem pushforward_ratio_tendsto_one {ι : Type*} {l : Filter ι}
    {P E_t : ι → ℝ} {E : ℝ} (hE : 0 < E)
    (hEt : Tendsto E_t l (𝓝 E)) (hP : Tendsto P l (𝓝 E)) :
    Tendsto (fun t => P t / E_t t) l (𝓝 1) := by
  have h : Tendsto (fun t => P t / E_t t) l (𝓝 (E / E)) := hP.div hEt hE.ne'
  rwa [div_self hE.ne'] at h

/-- Pushforward ratio convergence from an explicit error bound `|P t - E| ≤ err t → 0`. -/
theorem pushforward_ratio_tendsto_one_of_error {ι : Type*} {l : Filter ι}
    {P E_t err : ι → ℝ} {E : ℝ} (hE : 0 < E)
    (hEt : Tendsto E_t l (𝓝 E))
    (herr_bound : ∀ᶠ t in l, |P t - E| ≤ err t)
    (herr : Tendsto err l (𝓝 0)) :
    Tendsto (fun t => P t / E_t t) l (𝓝 1) := by
  have hP : Tendsto P l (𝓝 E) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ herr
    simpa [Real.norm_eq_abs] using herr_bound
  exact pushforward_ratio_tendsto_one hE hEt hP

end PushforwardRatio

/-! ### Part 4: Uniform modulus of absolute continuity (`eq:omega`) -/

section AbsoluteContinuityModulus

/-- Uniform modulus of absolute continuity of the measure `S ∂μ`:
`acModulus μ S δ = sup { ∫ y in V, S y ∂μ | MeasurableSet V ∧ μ V ≤ ENNReal.ofReal δ }`. -/
noncomputable def acModulus {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (S : Y → ℝ) (δ : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ V : Set Y, MeasurableSet V ∧ μ V ≤ ENNReal.ofReal δ ∧
    r = ∫ y in V, S y ∂μ }

/-- Truncation-plus-tail bound (`eq:omega`): for `S ≥ 0` integrable, `M ≥ 0`, `δ ≥ 0`, and
`μ V ≤ ENNReal.ofReal δ`, `∫ y in V, S y ∂μ ≤ M * δ + ∫ y in {y | M < S y}, S y ∂μ`. -/
theorem setIntegral_le_mul_add_tail {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {S : Y → ℝ} (hS : Integrable S μ) (hS_nn : 0 ≤ᵐ[μ] S)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) {V : Set Y} (hV : μ V ≤ ENNReal.ofReal δ) :
    ∫ y in V, S y ∂μ ≤ M * δ + ∫ y in {y | M < S y}, S y ∂μ := by
  let S' : Y → ℝ := hS.aestronglyMeasurable.mk S
  have hS'_meas : StronglyMeasurable S' := hS.aestronglyMeasurable.stronglyMeasurable_mk
  have hSS' : S =ᵐ[μ] S' := hS.aestronglyMeasurable.ae_eq_mk
  have hS'_int : Integrable S' μ := hS.congr hSS'
  have hS'_nn : 0 ≤ᵐ[μ] S' := by
    filter_upwards [hS_nn, hSS'] with y hy heq
    rwa [← heq]
  let T' : Set Y := {y | M < S' y}
  have hT'_meas : MeasurableSet T' := measurableSet_lt measurable_const hS'_meas.measurable
  have hT_ae : ({y | M < S y} : Set Y) =ᵐ[μ] T' :=
    hSS'.mono fun y hy => propext (by simp [T', hy])
  have hV_eq : ∫ y in V, S y ∂μ = ∫ y in V, S' y ∂μ :=
    integral_congr_ae (ae_restrict_of_ae hSS')
  have hT_eq : ∫ y in {y | M < S y}, S y ∂μ = ∫ y in T', S' y ∂μ := by
    rw [Measure.restrict_congr_set hT_ae]
    exact integral_congr_ae (ae_restrict_of_ae hSS')
  rw [hV_eq, hT_eq]
  have hV_fin : μ V < ⊤ := hV.trans_lt ENNReal.ofReal_lt_top
  have hconst_int : IntegrableOn (fun _ : Y => M) V μ := integrableOn_const hV_fin.ne
  have hind_int : Integrable (T'.indicator S') μ := hS'_int.indicator hT'_meas
  have hpt : ∀ y : Y, S' y ≤ M + T'.indicator S' y := by
    intro y
    by_cases hy : y ∈ T'
    · rw [Set.indicator_of_mem hy]; linarith
    · rw [Set.indicator_of_notMem hy, add_zero]
      exact le_of_not_gt hy
  have h1 : ∫ y in V, S' y ∂μ ≤ ∫ y in V, (M + T'.indicator S' y) ∂μ :=
    integral_mono hS'_int.integrableOn (hconst_int.add hind_int.integrableOn) hpt
  have h2 : ∫ y in V, (M + T'.indicator S' y) ∂μ =
      (∫ _ in V, M ∂μ) + ∫ y in V, T'.indicator S' y ∂μ :=
    integral_add hconst_int hind_int.integrableOn
  have hconst_le : ∫ _ in V, M ∂μ ≤ M * δ := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    have htoReal : (μ V).toReal ≤ δ := by
      calc (μ V).toReal
          ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hV
        _ = δ := ENNReal.toReal_ofReal hδ
    exact mul_le_mul_of_nonneg_left htoReal hM
  have hind_nn : 0 ≤ᵐ[μ] T'.indicator S' :=
    hS'_nn.mono fun y hy => Set.indicator_apply_nonneg fun _ => hy
  have htail_le : ∫ y in V, T'.indicator S' y ∂μ ≤ ∫ y in T', S' y ∂μ := by
    calc ∫ y in V, T'.indicator S' y ∂μ
        ≤ ∫ y, T'.indicator S' y ∂μ := setIntegral_le_integral hind_int hind_nn
      _ = ∫ y in T', S' y ∂μ := integral_indicator hT'_meas
  linarith

private lemma acModulus_bddAbove {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {S : Y → ℝ} (hS : Integrable S μ) (hS_nn : 0 ≤ᵐ[μ] S) (δ : ℝ) :
    BddAbove { r : ℝ | ∃ V : Set Y, MeasurableSet V ∧ μ V ≤ ENNReal.ofReal δ ∧
      r = ∫ y in V, S y ∂μ } := by
  refine ⟨∫ y, S y ∂μ, ?_⟩
  rintro r ⟨V, _, _, rfl⟩
  exact setIntegral_le_integral hS hS_nn

private lemma acModulus_nonempty {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (S : Y → ℝ) (δ : ℝ) :
    ({ r : ℝ | ∃ V : Set Y, MeasurableSet V ∧ μ V ≤ ENNReal.ofReal δ ∧
      r = ∫ y in V, S y ∂μ }).Nonempty :=
  ⟨0, ∅, MeasurableSet.empty, by simp, by simp⟩

/-- Every measurable set `V` of `μ`-measure at most `ENNReal.ofReal δ` has `S`-integral bounded
by `acModulus μ S δ`. -/
theorem setIntegral_le_acModulus {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {S : Y → ℝ} (hS : Integrable S μ) (hS_nn : 0 ≤ᵐ[μ] S)
    {δ : ℝ} {V : Set Y} (hV_meas : MeasurableSet V) (hV : μ V ≤ ENNReal.ofReal δ) :
    ∫ y in V, S y ∂μ ≤ acModulus μ S δ :=
  le_csSup (acModulus_bddAbove hS hS_nn δ) ⟨V, hV_meas, hV, rfl⟩

/-- `acModulus μ S δ` is nonnegative. -/
lemma acModulus_nonneg {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {S : Y → ℝ} (hS : Integrable S μ) (hS_nn : 0 ≤ᵐ[μ] S) (δ : ℝ) :
    0 ≤ acModulus μ S δ :=
  le_csSup (acModulus_bddAbove hS hS_nn δ) ⟨∅, MeasurableSet.empty, by simp, by simp⟩

/-- Truncation-plus-tail upper bound on `acModulus μ S δ`. -/
theorem acModulus_le_mul_add_tail {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {S : Y → ℝ} (hS : Integrable S μ) (hS_nn : 0 ≤ᵐ[μ] S)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) :
    acModulus μ S δ ≤ M * δ + ∫ y in {y | M < S y}, S y ∂μ := by
  refine csSup_le (acModulus_nonempty μ S δ) ?_
  rintro r ⟨V, _, hV, rfl⟩
  exact setIntegral_le_mul_add_tail hS hS_nn hM hδ hV

/-- The tail integral `∫ y in {y | n < S y}, S y ∂μ` tends to `0` as `n → ∞`. -/
private lemma tail_integral_nat_tendsto_zero {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {S : Y → ℝ} (hS : Integrable S μ) :
    Tendsto (fun n : ℕ => ∫ y in {y | (n : ℝ) < S y}, S y ∂μ) atTop (𝓝 0) := by
  let S' : Y → ℝ := hS.aestronglyMeasurable.mk S
  have hS'_meas : StronglyMeasurable S' := hS.aestronglyMeasurable.stronglyMeasurable_mk
  have hSS' : S =ᵐ[μ] S' := hS.aestronglyMeasurable.ae_eq_mk
  have hS'_int : Integrable S' μ := hS.congr hSS'
  have hT_meas : ∀ n : ℕ, MeasurableSet {y | (n : ℝ) < S' y} := fun n =>
    measurableSet_lt measurable_const hS'_meas.measurable
  have hlim : Tendsto (fun n : ℕ => ∫ y, ({y | (n : ℝ) < S' y}).indicator S' y ∂μ)
      atTop (𝓝 (∫ _ : Y, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖S' y‖) ?_ hS'_int.norm ?_ ?_
    · exact fun n => (hS'_meas.indicator (hT_meas n)).aestronglyMeasurable
    · exact fun n => Eventually.of_forall fun y => norm_indicator_le_norm_self _ _
    · refine Eventually.of_forall fun y => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (S' y)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnot : y ∉ {y | (n : ℝ) < S' y} := not_lt.mpr (hN.trans (Nat.cast_le.mpr hn))
      simp [Set.indicator_of_notMem hnot]
  rw [integral_zero] at hlim
  refine hlim.congr fun n => ?_
  rw [integral_indicator (hT_meas n)]
  have hT_ae : ({y | (n : ℝ) < S' y} : Set Y) =ᵐ[μ] {y | (n : ℝ) < S y} :=
    hSS'.symm.mono fun y hy => propext (by simp [hy])
  rw [Measure.restrict_congr_set hT_ae]
  exact integral_congr_ae (ae_restrict_of_ae hSS'.symm)

/-- Uniform modulus of absolute continuity tends to `0` as `δ ↓ 0` (`eq:omega`). -/
theorem acModulus_tendsto_zero {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {S : Y → ℝ} (hS : Integrable S μ) (hS_nn : 0 ≤ᵐ[μ] S) :
    Tendsto (acModulus μ S) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail := (tail_integral_nat_tendsto_zero hS).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨n, hn1, hntail⟩ := ((eventually_ge_atTop (1 : ℕ)).and htail).exists
  have hMpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hδ0 : (0 : ℝ) < ε / (2 * (n : ℝ)) := by positivity
  have hmem : Set.Ioo (0 : ℝ) (ε / (2 * (n : ℝ))) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ0
  filter_upwards [hmem] with δ hδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (acModulus_nonneg hS hS_nn δ)]
  have hle := acModulus_le_mul_add_tail hS hS_nn hMpos.le hδ.1.le
  have hmul : (n : ℝ) * δ < ε / 2 := by
    have hlt := mul_lt_mul_of_pos_left hδ.2 hMpos
    have heq : (n : ℝ) * (ε / (2 * (n : ℝ))) = ε / 2 := by field_simp
    linarith
  linarith

/-- Concrete `ε`-`δ` form of uniform absolute continuity (`eq:omega`). -/
theorem exists_setIntegral_lt_of_measure_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {S : Y → ℝ} (hS : Integrable S μ) (hS_nn : 0 ≤ᵐ[μ] S) :
    ∀ ε > 0, ∃ δ > 0, ∀ V : Set Y, MeasurableSet V → μ V ≤ ENNReal.ofReal δ →
      ∫ y in V, S y ∂μ < ε := by
  intro ε hε
  have hev := (acModulus_tendsto_zero hS hS_nn).eventually (gt_mem_nhds hε)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r / 2, half_pos hr, fun V hV_meas hV => ?_⟩
  have hlt : acModulus μ S (r / 2) < ε := by
    refine hball ?_ (half_pos hr)
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    linarith
  exact (setIntegral_le_acModulus hS hS_nn hV_meas hV).trans_lt hlt

end AbsoluteContinuityModulus

end Thurston.Core
