import Mathlib

/-!
# Lemma 2.A (`l:pushforward`), holomorphy: push-forward of an integrable holomorphic differential

Standalone pure-Mathlib proof of the holomorphy of the push-forward `f_* η` for S. van Strien,
*The Thurston algorithm for meromorphic and rational maps* (version 22, 3 December 2026),
Lemma 2.A (`l:pushforward`).

Let `f : ℂ → ℂ` be entire and a covering map over the complement of a finite set `B`, and let
`η : ℂ → ℂ` be holomorphic off a finite set `M` with `f(M) ⊆ B` and `|η|` integrable on `ℂ`.
Then the push-forward coefficient
```
  (f_* η)(w) = ∑_{f(z) = w} η(z) / f'(z)²
```
(`pushCoeff f η`) is holomorphic on `Bᶜ` (`pushHolomorphic`).

The proof follows the standard argument:
1. Over a disk `D = B(w₀, r) ⊆ Bᶜ`, the covering map `f` has a complete family of holomorphic
   inverse branches `ψ_j` with pairwise disjoint images (`exists_branches`), using
   `deriv_ne_zero_of_isCoveringMapOn`.
2. The terms `u_j = η(ψ_j) ψ_j'²` (`pull`) are holomorphic on `D` (`differentiableOn_pull`), and
   their `L¹` norms on `D` equal the integrals of `|η|` over the disjoint images `ψ_j(D)`
   (`integral_pull_eq`), hence are summable (`summable_mass`).
3. The area mean-value inequality (`area_mean`, proved from the circle mean value and polar
   coordinates) bounds `|u_j|` on `B(w₀, r/2)` uniformly by a constant times its `L¹` norm on `D`.
4. Weierstrass's M-test (`Complex.differentiableOn_tsum_of_summable_norm`) yields holomorphy of
   `∑_j u_j`, which equals `pushCoeff f η` on `D` (`pushCoeff_eq_tsum_pull`).
-/

open Filter Topology MeasureTheory Metric Set
open scoped ENNReal

namespace Thurston.Core

/-! ## Definitions and basic holomorphic helpers -/

/-- The coefficient of the push-forward `H_* η` at `w`: the sum of `η(z) / H'(z)²` over the
fibre `H⁻¹(w)`. -/
noncomputable def pushCoeff (H η : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∑' z : {z : ℂ // H z = w}, η z / deriv H z ^ 2

/-- The pullback `ψ^* η` of a quadratic differential coefficient: `η(ψ(w)) ψ'(w)²`. -/
noncomputable def pull (ψ η : ℂ → ℂ) (w : ℂ) : ℂ :=
  η (ψ w) * deriv ψ w ^ 2

/-- The statement that the push-forward of an integrable holomorphic quadratic differential under
an entire map that is a covering map off a finite set `B` is holomorphic off `B`. -/
def PushHolomorphic : Prop :=
  ∀ (f η : ℂ → ℂ) (B M : Set ℂ), Differentiable ℂ f → B.Finite → IsCoveringMapOn f Bᶜ →
    M.Finite → (∀ a ∈ M, f a ∈ B) → DifferentiableOn ℂ η Mᶜ → Integrable (fun z => ‖η z‖) →
    DifferentiableOn ℂ (pushCoeff f η) Bᶜ

/-- The real Jacobian determinant of multiplication by a complex number `c` is `|c|²`. -/
lemma det_smul_one_complex (c : ℂ) : (c • (1 : ℂ →L[ℝ] ℂ)).det = ‖c‖ ^ 2 := by
  have h : ((c • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ c := by
    apply LinearMap.ext
    intro z
    simp
  rw [ContinuousLinearMap.det, h, ← Algebra.norm_apply, Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq]

/-- A holomorphic function that is injective near a point has nonzero derivative there. -/
lemma deriv_ne_zero_of_injOn_nhds {f : ℂ → ℂ} {z₁ : ℂ} (hf : AnalyticAt ℂ f z₁) {N : Set ℂ}
    (hN : N ∈ 𝓝 z₁) (hinj : Set.InjOn f N) : deriv f z₁ ≠ 0 := by
  intro hd0
  have hz₁N : z₁ ∈ N := mem_of_mem_nhds hN
  have hNev : ∀ᶠ z in 𝓝 z₁, z ∈ N := hN
  have hpt : ∀ {p : ℂ → Prop}, (∀ᶠ z in 𝓝 z₁, p z) → ∃ z, z ≠ z₁ ∧ p z := by
    intro p hp
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hp
    refine ⟨z₁ + ((ε / 2 : ℝ) : ℂ), ?_, hball ?_⟩
    · intro h
      have h2 : (((ε / 2 : ℝ) : ℂ)) = 0 := by linear_combination h
      have h3 : (ε / 2 : ℝ) = 0 := by exact_mod_cast h2
      linarith
    · rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      linarith
  have hF : AnalyticAt ℂ (fun z => f z - f z₁) z₁ := hf.sub analyticAt_const
  have hnz : ¬ ∀ᶠ z in 𝓝 z₁, f z - f z₁ = 0 := by
    intro hev
    obtain ⟨z, hz, hz0, hzN⟩ := hpt (hev.and hNev)
    exact hz (hinj hzN hz₁N (sub_eq_zero.mp hz0))
  obtain ⟨n, g, hg, hg0, hfac⟩ := hF.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnz
  have hn0 : n ≠ 0 := by
    intro h0
    have h1 := hfac.self_of_nhds
    rw [h0, pow_zero, one_smul, sub_self] at h1
    exact hg0 h1.symm
  have hn1 : n ≠ 1 := by
    intro h1
    have h2 : (fun z => f z - f z₁) =ᶠ[𝓝 z₁] fun z => (z - z₁) * g z := by
      filter_upwards [hfac] with z hz
      rw [hz, h1, pow_one, smul_eq_mul]
    have h3 : HasDerivAt (fun z => (z - z₁) * g z) (1 * g z₁ + (z₁ - z₁) * deriv g z₁) z₁ :=
      ((hasDerivAt_id z₁).sub_const z₁).mul hg.differentiableAt.hasDerivAt
    have h4 : deriv (fun z => f z - f z₁) z₁ = g z₁ := by
      rw [h2.deriv_eq, h3.deriv]
      ring
    rw [deriv_sub_const, hd0] at h4
    exact hg0 h4.symm
  have hn2 : 1 < n := by omega
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (g z₁) (Nat.pos_of_ne_zero hn0)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hc
    exact hg0 hc.symm
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, ∀ z,
      h z = (z - z₁) * c * Complex.exp (Complex.log (g z / g z₁) / n) := ⟨_, fun _ => rfl⟩
  have han : AnalyticAt ℂ h z₁ := by
    have h1 : AnalyticAt ℂ (fun z => g z / g z₁) z₁ := hg.div_const
    have h2 : AnalyticAt ℂ (fun z => Complex.log (g z / g z₁)) z₁ :=
      h1.clog (by rw [div_self hg0]; exact Complex.one_mem_slitPlane)
    have h3 : AnalyticAt ℂ (fun z => Complex.exp (Complex.log (g z / g z₁) / n)) z₁ :=
      h2.div_const.cexp'
    have h4 : AnalyticAt ℂ (fun z => (z - z₁) * c * Complex.exp (Complex.log (g z / g z₁) / n))
        z₁ := ((analyticAt_id.sub analyticAt_const).mul analyticAt_const).mul h3
    exact h4.congr (Eventually.of_forall fun z => (hh z).symm)
  have hh0 : h z₁ = 0 := by rw [hh, sub_self, zero_mul, zero_mul]
  have hhne : ∀ z, z ≠ z₁ → h z ≠ 0 := fun z hz => by
    rw [hh]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hz) hc0) (Complex.exp_ne_zero _)
  have heq : ∀ᶠ z in 𝓝 z₁, f z - f z₁ = h z ^ n := by
    filter_upwards [hfac, hg.continuousAt.eventually_ne hg0] with z hz hgz
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have h1 : Complex.exp (Complex.log (g z / g z₁) / n) ^ n = g z / g z₁ := by
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hnC, Complex.exp_log (div_ne_zero hgz hg0)]
    rw [hz, smul_eq_mul, hh, mul_pow, mul_pow, h1, hc]
    field_simp
  have hmap : 𝓝 (h z₁) ≤ map h (𝓝 z₁) := by
    rcases han.eventually_constant_or_nhds_le_map_nhds with hconst | hm
    · exfalso
      obtain ⟨z, hz, hzc⟩ := hpt hconst
      exact hhne z hz (hzc.trans hh0)
    · exact hm
  have hN' : N ∩ {z | f z - f z₁ = h z ^ n} ∈ 𝓝 z₁ := inter_mem hN heq
  have himg := hmap (image_mem_map hN')
  rw [hh0] at himg
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp himg
  have hω := Complex.isPrimitiveRoot_exp n hn0
  obtain ⟨ω, hωdef⟩ : ∃ ω : ℂ, ω = Complex.exp (2 * Real.pi * Complex.I / n) := ⟨_, rfl⟩
  rw [← hωdef] at hω
  have hωn : ω ^ n = 1 := hω.pow_eq_one
  have hω1 : ω ≠ 1 := hω.ne_one hn2
  have hωnorm : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hωn hn0
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = ((ε / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact_mod_cast (half_pos hε).ne'
  have hunorm : ‖u‖ = ε / 2 := by
    rw [hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
  have hu1 : u ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, hunorm]
    linarith
  have hu2 : ω * u ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, norm_mul, hωnorm, one_mul, hunorm]
    linarith
  obtain ⟨z, ⟨hzN, hzf⟩, hzu⟩ := hball hu1
  obtain ⟨z', ⟨hz'N, hz'f⟩, hz'u⟩ := hball hu2
  have hzf' : f z - f z₁ = h z ^ n := hzf
  have hz'f' : f z' - f z₁ = h z' ^ n := hz'f
  have hsame : f z = f z' := by
    have h1 : f z - f z₁ = f z' - f z₁ := by
      rw [hzf', hz'f', hzu, hz'u, mul_pow, hωn, one_mul]
    exact sub_left_injective h1
  have hzz : z = z' := hinj hzN hz'N hsame
  rw [hzz, hz'u] at hzu
  have h2 : (ω - 1) * u = 0 := by linear_combination hzu
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact hω1 (sub_eq_zero.mp h3)
  · exact hu0 h3

/-- An entire map has nonzero derivative at every point over a set on which it is a covering
map. -/
lemma deriv_ne_zero_of_isCoveringMapOn {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    {s : Set ℂ} (cov : IsCoveringMapOn H s) {z : ℂ} (hz : H z ∈ s) : deriv H z ≠ 0 := by
  obtain ⟨e, hze, he⟩ := cov.isLocalHomeomorphOn z hz
  have hinj : Set.InjOn H e.source := by
    rw [he]
    exact e.injOn
  exact deriv_ne_zero_of_injOn_nhds (hH.analyticAt z) (e.open_source.mem_nhds hze) hinj

/-! ## The area mean-value inequality -/

/-- A translate `c + z` lies in the disk `B(c, r)` exactly when `z` lies in `B(0, r)`. -/
lemma add_mem_ball_iff {c z : ℂ} {r : ℝ} : c + z ∈ ball c r ↔ z ∈ ball (0 : ℂ) r := by
  simp [mem_ball, dist_eq_norm]

/-- The point of polar coordinates `(s, θ)` moved to the centre `c` is `circleMap c s θ`. -/
lemma add_polarCoord_symm (c : ℂ) (s θ : ℝ) :
    c + Complex.polarCoord.symm (s, θ) = circleMap c s θ := by
  simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- The integral over `(-π, π)` of a function holomorphic on `B(c, r)` along the circle of radius
`s < r` about `c` is `2π` times its value at `c`. -/
lemma integral_circle_eq {u : ℂ → ℂ} {c : ℂ} {s r : ℝ} (hs : 0 < s) (hsr : s < r)
    (hu : DifferentiableOn ℂ u (ball c r)) :
    ∫ θ in Ioo (-Real.pi) Real.pi, u (c + Complex.polarCoord.symm (s, θ)) =
      (2 * Real.pi : ℂ) * u c := by
  have hd : DiffContOnCl ℂ u (ball c |s|) := by
    rw [abs_of_pos hs]
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball c hs.ne']
    exact hu.mono (closedBall_subset_ball hsr)
  have hmv := hd.circleAverage
  have hper : Function.Periodic (fun θ => u (circleMap c s θ)) (2 * Real.pi) := fun θ => by
    simp only [periodic_circleMap c s θ]
  simp_rw [add_polarCoord_symm]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have h2 := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h2
  rw [h2]
  rw [Real.circleAverage_def] at hmv
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_pos
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rw [← hmv, Complex.real_smul]
  push_cast
  field_simp

/-- The integral of `s` over `(0, r)` is `r² / 2`, in `ℝ≥0∞`. -/
lemma lintegral_Ioo_ofReal_id {r : ℝ} (hr : 0 < r) :
    ∫⁻ s in Ioo 0 r, ENNReal.ofReal s = ENNReal.ofReal (r ^ 2 / 2) := by
  have hint : IntegrableOn (fun s : ℝ => s) (Ioo 0 r) :=
    (continuous_id.integrableOn_Icc (a := 0) (b := r)).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => hs.1.le)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le, integral_id]
  congr 1
  ring

/-- **The area mean-value inequality**, in `ℝ≥0∞`: if `u` is holomorphic on the disk `B(c, r)`,
then `π r² |u(c)| ≤ ∫_{B(c, r)} |u|`. -/
theorem area_mean_lintegral {u : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hu : DifferentiableOn ℂ u (ball c r)) :
    ENNReal.ofReal (Real.pi * r ^ 2) * ‖u c‖ₑ ≤ ∫⁻ z in ball c r, ‖u z‖ₑ := by
  classical
  set G : ℂ → ℝ≥0∞ := (ball (0 : ℂ) r).indicator (fun z => ‖u (c + z)‖ₑ) with hG
  have hGm : Measurable G := by
    have hcont : ContinuousOn (fun z => ‖u (c + z)‖ₑ) (ball (0 : ℂ) r) := by
      have h1 : ContinuousOn (fun z => u (c + z)) (ball (0 : ℂ) r) :=
        hu.continuousOn.comp (by fun_prop) (fun z hz => add_mem_ball_iff.2 hz)
      exact continuous_enorm.comp_continuousOn h1
    rw [hG, ← piecewise_eq_indicator]
    exact hcont.measurable_piecewise continuousOn_const measurableSet_ball
  have htrans : ∫⁻ z in ball c r, ‖u z‖ₑ = ∫⁻ z, G z := by
    rw [← lintegral_indicator measurableSet_ball,
      ← lintegral_add_left_eq_self _ c]
    refine lintegral_congr fun z => ?_
    simp only [hG, indicator, add_mem_ball_iff]
  set F : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1 • G (Complex.polarCoord.symm p) with hF
  have hsymm : Measurable (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    have h : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
        fun p => Complex.measurableEquivRealProd.symm (polarCoord.symm p) :=
      funext fun p => (Complex.measurableEquivRealProd_symm_polarCoord_symm_apply p).symm
    rw [h]
    exact Complex.measurableEquivRealProd.symm.measurable.comp continuous_polarCoord_symm.measurable
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp measurable_fst).smul (hGm.comp hsymm)
  have hpolar : ∫⁻ z, G z =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi, F (s, θ) := by
    rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
      ← Measure.prod_restrict, lintegral_prod _ hFm.aemeasurable]
  have hinner : ∀ s ∈ Ioo 0 r, ENNReal.ofReal s * ENNReal.ofReal (2 * Real.pi * ‖u c‖) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, F (s, θ) := by
    intro s hs
    have h1 : ∀ θ, F (s, θ) = ENNReal.ofReal s * ‖u (c + Complex.polarCoord.symm (s, θ))‖ₑ := by
      intro θ
      have hmem : Complex.polarCoord.symm (s, θ) ∈ ball (0 : ℂ) r := by
        rw [mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hs.1]
        exact hs.2
      simp only [hF, hG, indicator_of_mem hmem, smul_eq_mul]
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    calc ENNReal.ofReal (2 * Real.pi * ‖u c‖)
        = ‖∫ θ in Ioo (-Real.pi) Real.pi, u (c + Complex.polarCoord.symm (s, θ))‖ₑ := by
          rw [integral_circle_eq hs.1 hs.2 hu, ← ofReal_norm, norm_mul]
          congr 1
          rw [Complex.norm_mul]
          simp [abs_of_pos Real.pi_pos]
      _ ≤ _ := enorm_integral_le_lintegral_enorm _
  have hK : ENNReal.ofReal (2 * Real.pi * ‖u c‖) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ENNReal.ofReal (Real.pi * r ^ 2) * ‖u c‖ₑ
      = (∫⁻ s in Ioo 0 r, ENNReal.ofReal s) * ENNReal.ofReal (2 * Real.pi * ‖u c‖) := by
        rw [lintegral_Ioo_ofReal_id hr, ← ENNReal.ofReal_mul (by positivity),
          ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ = ∫⁻ s in Ioo 0 r, ENNReal.ofReal s * ENNReal.ofReal (2 * Real.pi * ‖u c‖) :=
        (lintegral_mul_const' _ _ hK).symm
    _ ≤ ∫⁻ s in Ioo 0 r, ∫⁻ θ in Ioo (-Real.pi) Real.pi, F (s, θ) :=
        setLIntegral_mono' measurableSet_Ioo hinner
    _ ≤ ∫⁻ s in Ioi 0, ∫⁻ θ in Ioo (-Real.pi) Real.pi, F (s, θ) :=
        lintegral_mono_set Ioo_subset_Ioi_self
    _ = ∫⁻ z in ball c r, ‖u z‖ₑ := by rw [htrans, hpolar]

/-- **The area mean-value inequality**: if `u` is holomorphic on the disk `B(c, r)` and `|u|` is
integrable there, then `|u(c)| ≤ (π r²)⁻¹ ∫_{B(c, r)} |u|`. -/
theorem area_mean {u : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hu : DifferentiableOn ℂ u (ball c r)) (hint : IntegrableOn (fun z => ‖u z‖) (ball c r)) :
    ‖u c‖ ≤ (Real.pi * r ^ 2)⁻¹ * ∫ z in ball c r, ‖u z‖ := by
  have hpos : 0 < Real.pi * r ^ 2 := by positivity
  have h1 := area_mean_lintegral hr hu
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hpos.le] at h1
  have h2 : ∫⁻ z in ball c r, ‖u z‖ₑ = ENNReal.ofReal (∫ z in ball c r, ‖u z‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z => norm_nonneg _)]
    exact lintegral_congr fun z => (ofReal_norm _).symm
  rw [h2, ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z => norm_nonneg _)] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
  exact h1

/-! ## Inverse branches over a disk -/

/-- Inverse branches of a covering over a disk `B(w₀, r)` inside the covered set, indexed by the
fibre over `w₀`: each is holomorphic on the disk and a right inverse of `f` there, their images are
pairwise disjoint, and every point over the disk is the value of one of them. -/
theorem exists_branches {f : ℂ → ℂ} (hf : Differentiable ℂ f) {s : Set ℂ}
    (cov : IsCoveringMapOn f s) {w₀ : ℂ} {r : ℝ} (hr : 0 < r) (hs : ball w₀ r ⊆ s) :
    ∃ ψ : {z : ℂ // f z = w₀} → ℂ → ℂ,
      (∀ j, DifferentiableOn ℂ (ψ j) (ball w₀ r)) ∧
      (∀ j, ∀ w ∈ ball w₀ r, f (ψ j w) = w) ∧
      (Pairwise fun j k => Disjoint (ψ j '' ball w₀ r) (ψ k '' ball w₀ r)) ∧
      ∀ w ∈ ball w₀ r, ∀ z, f z = w → ∃ j, ψ j w = z := by
  classical
  have : ContractibleSpace (ball w₀ r) :=
    (convex_ball w₀ r).contractibleSpace ⟨w₀, mem_ball_self hr⟩
  have : LocallyPathConnectedSpace (ball w₀ r) := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨g, hg⟩ : ∃ g : C(ball w₀ r, ℂ), ∀ a, g a = a.1 :=
    ⟨⟨fun a => a.1, by fun_prop⟩, fun _ => rfl⟩
  have hgs : ∀ a, g a ∈ s := fun a => by
    rw [hg a]
    exact hs a.2
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ball w₀ r, a₀.1 = w₀ := ⟨⟨w₀, mem_ball_self hr⟩, rfl⟩
  have huniq : ∀ (F G : C(ball w₀ r, ℂ)) (a : ball w₀ r), f ∘ F = g → f ∘ G = g →
      F a = G a → F = G := by
    intro F G a hF hG hFG
    have hu := cov.existsUnique_continuousMap_lifts g (a₀ := a) (e₀ := F a) (congrFun hF a) hgs
    exact hu.unique ⟨rfl, hF⟩ ⟨hFG.symm, hG⟩
  have hex : ∀ j : {z : ℂ // f z = w₀},
      ∃ F : C(ball w₀ r, ℂ), F a₀ = j.1 ∧ f ∘ F = g := fun j =>
    (cov.existsUnique_continuousMap_lifts g (a₀ := a₀) (e₀ := j.1)
      (by rw [hg a₀, ha₀]; exact j.2) hgs).exists
  choose F hF₀ hFlift using hex
  obtain ⟨ψ, hval⟩ : ∃ ψ : {z : ℂ // f z = w₀} → ℂ → ℂ,
      ∀ j w (hw : w ∈ ball w₀ r), ψ j w = F j ⟨w, hw⟩ :=
    ⟨fun j w => if hw : w ∈ ball w₀ r then F j ⟨w, hw⟩ else 0, fun j w hw => by simp [hw]⟩
  have hfψ : ∀ j, ∀ w ∈ ball w₀ r, f (ψ j w) = w := by
    intro j w hw
    have h1 := congrFun (hFlift j) ⟨w, hw⟩
    rw [hg] at h1
    rw [hval j w hw]
    exact h1
  have hcont : ∀ j, ContinuousOn (ψ j) (ball w₀ r) := by
    intro j
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : (ball w₀ r).domRestrict (ψ j) = F j := funext fun a => hval j a.1 a.2
    rw [h1]
    exact (F j).continuous
  refine ⟨ψ, fun j w hw => ?_, hfψ, ?_, ?_⟩
  · have hnhds : ball w₀ r ∈ 𝓝 w := isOpen_ball.mem_nhds hw
    have hca : ContinuousAt (ψ j) w := (hcont j).continuousAt hnhds
    have hne : deriv f (ψ j w) ≠ 0 :=
      deriv_ne_zero_of_isCoveringMapOn hf cov (by rw [hfψ j w hw]; exact hs hw)
    have hstrict : HasStrictDerivAt f (deriv f (ψ j w)) (ψ j w) :=
      (hf.analyticAt (ψ j w)).hasStrictDerivAt
    obtain ⟨gi, hgi⟩ : ∃ gi : ℂ → ℂ, gi = hstrict.localInverse f (deriv f (ψ j w)) (ψ j w) hne :=
      ⟨_, rfl⟩
    have hleft : ∀ᶠ x in 𝓝 (ψ j w), gi (f x) = x := by
      rw [hgi]
      exact hstrict.eventually_left_inverse hne
    have hgd : DifferentiableAt ℂ gi (f (ψ j w)) := by
      rw [hgi]
      exact (hstrict.to_localInverse hne).hasDerivAt.differentiableAt
    rw [hfψ j w hw] at hgd
    have hev : ψ j =ᶠ[𝓝 w] gi := by
      filter_upwards [hca.eventually hleft, hnhds] with w' h1 h2
      calc ψ j w' = gi (f (ψ j w')) := h1.symm
        _ = gi w' := by rw [hfψ j w' h2]
    exact (hgd.congr_of_eventuallyEq hev).differentiableWithinAt
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro z ⟨w, hw, rfl⟩ ⟨w', hw', hw'z⟩
    have hww : w' = w := by rw [← hfψ k w' hw', hw'z, hfψ j w hw]
    subst hww
    have hFeq : F k = F j := huniq (F k) (F j) ⟨w', hw⟩ (hFlift k) (hFlift j)
      (by rw [← hval k w' hw, ← hval j w' hw]; exact hw'z)
    have hkj : k = j := Subtype.ext (by rw [← hF₀ k, ← hF₀ j, hFeq])
    exact hjk hkj.symm
  · intro w hw z hz
    obtain ⟨G, hG₁, hG₂⟩ := (cov.existsUnique_continuousMap_lifts g (a₀ := ⟨w, hw⟩) (e₀ := z)
      (by rw [hg]; exact hz) hgs).exists
    have hj : f (G a₀) = w₀ := by
      have h1 := congrFun hG₂ a₀
      rw [hg a₀, ha₀] at h1
      exact h1
    refine ⟨⟨G a₀, hj⟩, ?_⟩
    have hFG : F ⟨G a₀, hj⟩ = G := huniq _ _ a₀ (hFlift _) hG₂ (hF₀ _)
    rw [hval _ w hw, hFG]
    exact hG₁

/-! ## The terms `u_j = η(ψ_j) ψ_j'²` -/

/-- A holomorphic map on a disk has the real derivative `ψ'(w) • 1` within the disk. -/
lemma hasFDerivWithinAt_of_differentiableOn {ψ : ℂ → ℂ} {w₀ : ℂ} {r : ℝ}
    (hψ : DifferentiableOn ℂ ψ (ball w₀ r)) :
    ∀ w ∈ ball w₀ r, HasFDerivWithinAt ψ (deriv ψ w • (1 : ℂ →L[ℝ] ℂ)) (ball w₀ r) w := by
  intro w hw
  have h1 : HasDerivAt ψ (deriv ψ w) w :=
    (hψ.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  exact h1.complexToReal_fderiv.hasFDerivWithinAt

/-- A right inverse of `f` on a set is injective there. -/
lemma injOn_of_rightInv {f ψ : ℂ → ℂ} {V : Set ℂ} (h : ∀ w ∈ V, f (ψ w) = w) : InjOn ψ V :=
  fun a ha b hb hab => by rw [← h a ha, hab, h b hb]

/-- The norm of `η(ψ) ψ'²` is the real Jacobian `|ψ'|²` of `ψ` times `|η ∘ ψ|`. -/
lemma norm_pull_eq (ψ η : ℂ → ℂ) (w : ℂ) :
    ‖pull ψ η w‖ = |(deriv ψ w • (1 : ℂ →L[ℝ] ℂ)).det| • ‖η (ψ w)‖ := by
  rw [det_smul_one_complex, abs_of_nonneg (by positivity), smul_eq_mul, pull, norm_mul, norm_pow]
  ring

/-- Change of variables: `∫_D |η(ψ) ψ'²| = ∫_{ψ(D)} |η|` for a holomorphic right inverse `ψ` of
`f` on the disk `D`. -/
theorem integral_pull_eq {f η ψ : ℂ → ℂ} {w₀ : ℂ} {r : ℝ}
    (hψd : DifferentiableOn ℂ ψ (ball w₀ r)) (hψ : ∀ w ∈ ball w₀ r, f (ψ w) = w) :
    ∫ w in ball w₀ r, ‖pull ψ η w‖ = ∫ z in ψ '' ball w₀ r, ‖η z‖ := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
    (hasFDerivWithinAt_of_differentiableOn hψd) (injOn_of_rightInv hψ)]
  exact setIntegral_congr_fun measurableSet_ball fun w _ => norm_pull_eq ψ η w

/-- If `|η|` is integrable, then `|η(ψ) ψ'²|` is integrable on the disk `D`, for a holomorphic
right inverse `ψ` of `f` on `D`. -/
theorem integrableOn_pull {f η ψ : ℂ → ℂ} {w₀ : ℂ} {r : ℝ}
    (hψd : DifferentiableOn ℂ ψ (ball w₀ r)) (hψ : ∀ w ∈ ball w₀ r, f (ψ w) = w)
    (hint : Integrable fun z => ‖η z‖) :
    IntegrableOn (fun w => ‖pull ψ η w‖) (ball w₀ r) := by
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_ball
    (hasFDerivWithinAt_of_differentiableOn hψd) (injOn_of_rightInv hψ)
    (fun z => ‖η z‖)).1 hint.integrableOn
  exact h.congr_fun (fun w _ => (norm_pull_eq ψ η w).symm) measurableSet_ball

/-- The `L¹` norms on `D` of the terms `η(ψ_j) ψ_j'²` are summable, for holomorphic right inverses
`ψ_j` of `f` on `D` with pairwise disjoint images, if `|η|` is integrable. -/
theorem summable_mass {f η : ℂ → ℂ} {ι : Type*} {ψ : ι → ℂ → ℂ} {w₀ : ℂ} {r : ℝ}
    (hψd : ∀ j, DifferentiableOn ℂ (ψ j) (ball w₀ r))
    (hψ : ∀ j, ∀ w ∈ ball w₀ r, f (ψ j w) = w)
    (hd : Pairwise fun j k => Disjoint (ψ j '' ball w₀ r) (ψ k '' ball w₀ r))
    (hint : Integrable fun z => ‖η z‖) :
    Summable fun j => ∫ w in ball w₀ r, ‖pull (ψ j) η w‖ := by
  have hmeas : ∀ j, MeasurableSet (ψ j '' ball w₀ r) := fun j =>
    measurable_image_of_fderivWithin measurableSet_ball
      (hasFDerivWithinAt_of_differentiableOn (hψd j)) (injOn_of_rightInv (hψ j))
  refine summable_of_sum_le (c := ∫ z, ‖η z‖) (fun j => integral_nonneg fun w => norm_nonneg _)
    fun u => ?_
  have h1 : ∑ j ∈ u, ∫ w in ball w₀ r, ‖pull (ψ j) η w‖ =
      ∑ j ∈ u, ∫ z in ψ j '' ball w₀ r, ‖η z‖ :=
    Finset.sum_congr rfl fun j _ => integral_pull_eq (hψd j) (hψ j)
  rw [h1, ← integral_biUnion_finset u (fun j _ => hmeas j) (fun j _ k _ hjk => hd hjk)
    (fun j _ => hint.integrableOn)]
  exact setIntegral_le_integral hint (Eventually.of_forall fun z => norm_nonneg _)

/-- The term `η(ψ) ψ'²` is holomorphic on a disk `D` off `B`, for a holomorphic right inverse `ψ`
of `f` on `D`, if `η` is holomorphic off a finite set `M` with `f(M) ⊆ B`. -/
theorem differentiableOn_pull {f η ψ : ℂ → ℂ} {B M : Set ℂ} {w₀ : ℂ} {r : ℝ} (hM : M.Finite)
    (hMB : ∀ a ∈ M, f a ∈ B) (hη : DifferentiableOn ℂ η Mᶜ) (hD : ball w₀ r ⊆ Bᶜ)
    (hψd : DifferentiableOn ℂ ψ (ball w₀ r)) (hψ : ∀ w ∈ ball w₀ r, f (ψ w) = w) :
    DifferentiableOn ℂ (pull ψ η) (ball w₀ r) := by
  intro w hw
  have hnot : ψ w ∉ M := by
    intro hm
    have h1 := hMB _ hm
    rw [hψ w hw] at h1
    exact hD hw h1
  have hηd : DifferentiableAt ℂ η (ψ w) :=
    hη.differentiableAt (hM.isClosed.isOpen_compl.mem_nhds hnot)
  have hψa : DifferentiableAt ℂ ψ w := hψd.differentiableAt (isOpen_ball.mem_nhds hw)
  have hdd : DifferentiableAt ℂ (deriv ψ) w :=
    (hψd.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hw)
  exact ((hηd.comp w hψa).mul (hdd.pow 2)).differentiableWithinAt

/-- On a disk `D` covered by a complete family of holomorphic right inverses `ψ_j` of an entire `f`
with pairwise disjoint images, `pushCoeff f η = Σ_j η(ψ_j) ψ_j'²`. -/
theorem pushCoeff_eq_tsum_pull {f η : ℂ → ℂ} (hf : Differentiable ℂ f) {ι : Type*}
    {ψ : ι → ℂ → ℂ} {w₀ : ℂ} {r : ℝ} (hψd : ∀ j, DifferentiableOn ℂ (ψ j) (ball w₀ r))
    (hψ : ∀ j, ∀ w ∈ ball w₀ r, f (ψ j w) = w)
    (hd : Pairwise fun j k => Disjoint (ψ j '' ball w₀ r) (ψ k '' ball w₀ r))
    (hc : ∀ w ∈ ball w₀ r, ∀ z, f z = w → ∃ j, ψ j w = z) {w : ℂ} (hw : w ∈ ball w₀ r) :
    pushCoeff f η w = ∑' j, pull (ψ j) η w := by
  have hbij : Function.Bijective (fun j => (⟨ψ j w, hψ j w hw⟩ : {z : ℂ // f z = w})) := by
    constructor
    · intro j k hjk
      by_contra hne
      have h1 : ψ k w = ψ j w := (congrArg Subtype.val hjk).symm
      exact Set.disjoint_left.mp (hd hne) ⟨w, hw, rfl⟩ ⟨w, hw, h1⟩
    · rintro ⟨z, hz⟩
      obtain ⟨j, hj⟩ := hc w hw z hz
      exact ⟨j, Subtype.ext hj⟩
  have hsum : pushCoeff f η w = ∑' j, η (ψ j w) / deriv f (ψ j w) ^ 2 := by
    unfold pushCoeff
    exact ((Equiv.ofBijective _ hbij).tsum_eq
      (fun z : {z : ℂ // f z = w} => η z / deriv f z ^ 2)).symm
  rw [hsum]
  refine tsum_congr fun j => ?_
  have hnhds : ball w₀ r ∈ 𝓝 w := isOpen_ball.mem_nhds hw
  have hψa : HasDerivAt (ψ j) (deriv (ψ j) w) w :=
    ((hψd j).differentiableAt hnhds).hasDerivAt
  have hcomp : HasDerivAt (fun w => f (ψ j w)) (deriv f (ψ j w) * deriv (ψ j) w) w :=
    (hf (ψ j w)).hasDerivAt.comp w hψa
  have hid : HasDerivAt (fun w => f (ψ j w)) 1 w :=
    (hasDerivAt_id' w).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun w' hw' => hψ j w' hw')
  have hone := hcomp.unique hid
  rw [pull, eq_inv_of_mul_eq_one_right hone, inv_pow, div_eq_mul_inv]

/-! ## Main theorem -/

/-- **Lemma 2.A (`l:pushforward`), holomorphy**: for `f` entire and a covering map over the
complement of a finite set `B`, and `η` holomorphic off a finite set `M` with `f(M) ⊆ B` and
`|η|` integrable, `pushCoeff f η` is holomorphic on `Bᶜ`. -/
theorem pushHolomorphic : PushHolomorphic := by
  intro f η B M hf hB cov hM hMB hη hint w₀ hw₀
  obtain ⟨r, hr, hD⟩ := Metric.isOpen_iff.1 hB.isClosed.isOpen_compl w₀ hw₀
  obtain ⟨ψ, hψd, hψ, hd, hc⟩ := exists_branches hf cov hr hD
  have hρ : 0 < r / 2 := half_pos hr
  have hsub : ∀ w ∈ ball w₀ (r / 2), ball w (r / 2) ⊆ ball w₀ r := by
    intro w hw
    refine ball_subset_ball' ?_
    rw [mem_ball] at hw
    linarith
  have hhalf : ball w₀ (r / 2) ⊆ ball w₀ r := ball_subset_ball (by linarith)
  have hle : ∀ j, ∀ w ∈ ball w₀ (r / 2), ‖pull (ψ j) η w‖ ≤
      (Real.pi * (r / 2) ^ 2)⁻¹ * ∫ v in ball w₀ r, ‖pull (ψ j) η v‖ := by
    intro j w hw
    have hdiff := differentiableOn_pull hM hMB hη hD (hψd j) (hψ j)
    have hi := integrableOn_pull (hψd j) (hψ j) hint
    calc ‖pull (ψ j) η w‖
        ≤ (Real.pi * (r / 2) ^ 2)⁻¹ * ∫ v in ball w (r / 2), ‖pull (ψ j) η v‖ :=
          area_mean hρ (hdiff.mono (hsub w hw)) (hi.mono_set (hsub w hw))
      _ ≤ (Real.pi * (r / 2) ^ 2)⁻¹ * ∫ v in ball w₀ r, ‖pull (ψ j) η v‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_mono_set hi (Eventually.of_forall fun v => norm_nonneg _)
            (Eventually.of_forall (hsub w hw))
  have hsum : DifferentiableOn ℂ (fun w => ∑' j, pull (ψ j) η w) (ball w₀ (r / 2)) :=
    Complex.differentiableOn_tsum_of_summable_norm ((summable_mass hψd hψ hd hint).mul_left _)
      (fun j => (differentiableOn_pull hM hMB hη hD (hψd j) (hψ j)).mono hhalf) isOpen_ball hle
  have heq : EqOn (pushCoeff f η) (fun w => ∑' j, pull (ψ j) η w) (ball w₀ (r / 2)) :=
    fun w hw => pushCoeff_eq_tsum_pull hf hψd hψ hd hc (hhalf hw)
  exact ((hsum.congr heq).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hρ))).differentiableWithinAt

end Thurston.Core
