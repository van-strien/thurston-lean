import Mathlib

/-!
# Lemma 5.1 (`l:hilbert`): quadratic decay in a Hilbert space

Lemma 5.1 (`l:hilbert`) of S. van Strien, *The Thurston algorithm for meromorphic and rational
maps* (research manuscript, version 22, 3 December 2026).

Paper statement. Let `ℋ` be a real Hilbert space, put `J_t(a, b) = ‖a‖² + e^{4t} ‖b‖²` on
`ℋ × ℋ`, and let `(a_s, b_s) ∈ ℋ × ℋ` for `s ≥ 0`. Suppose that `E_t = J_t(a_t, b_t)`
increases to a finite limit `E`, and that `E_t ≤ J_t(a, b)` for every `t ≥ 0` and every finite
convex combination `(a, b)` of the pairs `(a_s, b_s)`. Then `e^{2s} ‖b_s‖ → 0`, and `a_s`
converges to some `v ∈ ℋ` with `‖v‖² = E`.

`Thurston.Core.lemma_5_1` is that statement. `Thurston.Core.lemma_5_1_core` is a slightly stronger
form: it asks for the minimality hypothesis at midpoints of two pairs only, which is all the
paper's proof uses.
-/

open Filter Topology

namespace Thurston.Core

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The quadratic functional `J_t(x, y) = ‖x‖² + e^{4t} ‖y‖²` on `H × H`. -/
noncomputable def J (t : ℝ) (x y : H) : ℝ :=
  ‖x‖ ^ 2 + Real.exp (4 * t) * ‖y‖ ^ 2

omit [InnerProductSpace ℝ H] in
/-- `J_t` increases with `t`. -/
lemma J_le_J_of_le {t s : ℝ} (h : t ≤ s) (x y : H) : J t x y ≤ J s x y := by
  unfold J
  have h1 : Real.exp (4 * t) ≤ Real.exp (4 * s) := Real.exp_le_exp.mpr (by linarith)
  have h2 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  linarith

/-- The parallelogram identity, written with the midpoint. -/
lemma norm_sub_sq_eq_midpoint (x y : H) :
    ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 - 4 * ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℝ x y
  have hm : ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ = 1 / 2 * ‖x + y‖ := by
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hm]
  linear_combination h

/-- The parallelogram identity for the quadratic functional `J_t`. -/
lemma J_parallelogram (t : ℝ) (x x' y y' : H) :
    J t (x - x') (y - y') =
      2 * J t x y + 2 * J t x' y'
        - 4 * J t ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x') ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y') := by
  unfold J
  have hx := norm_sub_sq_eq_midpoint x x'
  have hy := norm_sub_sq_eq_midpoint y y'
  linear_combination hx + Real.exp (4 * t) * hy

/-- Lemma 5.1 with the minimality hypothesis at midpoints only. -/
theorem lemma_5_1_core [CompleteSpace H] (a b : ℝ → H) (E : ℝ)
    (hmono : ∀ s t, 0 ≤ s → s ≤ t → J s (a s) (b s) ≤ J t (a t) (b t))
    (hlim : Tendsto (fun t => J t (a t) (b t)) atTop (𝓝 E))
    (hmid : ∀ t s u, 0 ≤ t → 0 ≤ s → 0 ≤ u →
      J t (a t) (b t) ≤
        J t ((1 / 2 : ℝ) • a s + (1 / 2 : ℝ) • a u) ((1 / 2 : ℝ) • b s + (1 / 2 : ℝ) • b u)) :
    Tendsto (fun s => Real.exp (2 * s) * ‖b s‖) atTop (𝓝 0) ∧
      ∃ v : H, Tendsto a atTop (𝓝 v) ∧ ‖v‖ ^ 2 = E := by
  -- The hypothesis for a single pair is the midpoint of that pair with itself.
  have hself : ∀ t s, 0 ≤ t → 0 ≤ s → J t (a t) (b t) ≤ J t (a s) (b s) := by
    intro t s ht hs
    have h := hmid t s s ht hs hs
    have e1 : (1 / 2 : ℝ) • a s + (1 / 2 : ℝ) • a s = a s := by
      rw [← add_smul]; norm_num
    have e2 : (1 / 2 : ℝ) • b s + (1 / 2 : ℝ) • b s = b s := by
      rw [← add_smul]; norm_num
    rwa [e1, e2] at h
  -- `E_t ≤ E`, because `E_t` increases to `E`.
  have hle : ∀ t, 0 ≤ t → J t (a t) (b t) ≤ E := by
    intro t ht
    exact ge_of_tendsto hlim ((eventually_ge_atTop t).mono fun s hs => hmono t s ht hs)
  -- Step 1: `(1 - e⁻⁴) e^{4s} ‖b_s‖² ≤ E_s - E_{s-1}`.
  have hc : (0 : ℝ) < 1 - Real.exp (-4) := by
    have h : Real.exp (-4) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at h
    linarith
  have hstep : ∀ s, 1 ≤ s →
      (1 - Real.exp (-4)) * (Real.exp (4 * s) * ‖b s‖ ^ 2) ≤
        J s (a s) (b s) - J (s - 1) (a (s - 1)) (b (s - 1)) := by
    intro s hs
    have h := hself (s - 1) s (by linarith) (by linarith)
    have hexp : Real.exp (4 * (s - 1)) = Real.exp (-4) * Real.exp (4 * s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold J at h ⊢
    rw [hexp] at h ⊢
    linarith
  have hsub : Tendsto (fun s : ℝ => s - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  have hshift : Tendsto (fun s : ℝ => J (s - 1) (a (s - 1)) (b (s - 1))) atTop (𝓝 E) :=
    hlim.comp hsub
  have hdiff : Tendsto (fun s : ℝ => J s (a s) (b s) - J (s - 1) (a (s - 1)) (b (s - 1)))
      atTop (𝓝 0) := by
    simpa using hlim.sub hshift
  have hX : Tendsto (fun s : ℝ => Real.exp (4 * s) * ‖b s‖ ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto
        (fun s : ℝ => (J s (a s) (b s) - J (s - 1) (a (s - 1)) (b (s - 1)))
          / (1 - Real.exp (-4))) atTop (𝓝 0) := by
      simpa using hdiff.div_const (1 - Real.exp (-4))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Eventually.of_forall fun s => by positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      rw [le_div_iff₀ hc]
      have := hstep s hs
      linarith
  have hfirst : Tendsto (fun s : ℝ => Real.exp (2 * s) * ‖b s‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hX
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun s => ?_
    change Real.sqrt (Real.exp (4 * s) * ‖b s‖ ^ 2) = Real.exp (2 * s) * ‖b s‖
    have h4 : Real.exp (4 * s) = Real.exp (2 * s) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [h4, ← mul_pow, Real.sqrt_sq (by positivity)]
  -- Step 2: for `s, u ≥ t ≥ 0`, `‖a_s - a_u‖² ≤ 4 (E - E_t)`.
  have hcauchy : ∀ t s u, 0 ≤ t → t ≤ s → t ≤ u →
      ‖a s - a u‖ ^ 2 ≤ 4 * (E - J t (a t) (b t)) := by
    intro t s u ht hs hu
    have hpar := J_parallelogram t (a s) (a u) (b s) (b u)
    have hm := hmid t s u ht (ht.trans hs) (ht.trans hu)
    have h1 : J t (a s) (b s) ≤ E := (J_le_J_of_le hs _ _).trans (hle s (ht.trans hs))
    have h2 : J t (a u) (b u) ≤ E := (J_le_J_of_le hu _ _).trans (hle u (ht.trans hu))
    have h3 : ‖a s - a u‖ ^ 2 ≤ J t (a s - a u) (b s - b u) := by
      unfold J
      have : 0 ≤ Real.exp (4 * t) * ‖b s - b u‖ ^ 2 := by positivity
      linarith
    linarith
  have hCS : CauchySeq a := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have h0 : Tendsto (fun t : ℝ => E - J t (a t) (b t)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := E)).sub hlim
    have hev : ∀ᶠ t in atTop, E - J t (a t) (b t) < ε ^ 2 / 4 :=
      h0.eventually (gt_mem_nhds (by positivity))
    obtain ⟨t, ht0, htε⟩ := ((eventually_ge_atTop (0 : ℝ)).and hev).exists
    refine ⟨t, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hsq := hcauchy t n t ht0 hn le_rfl
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_self_le_mul_self hε.le hcon
    nlinarith
  -- Step 3: the limit `v` exists and `‖v‖² = lim (E_s - e^{4s} ‖b_s‖²) = E`.
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hCS
  refine ⟨hfirst, v, hv, ?_⟩
  have hnorm : Tendsto (fun s : ℝ => ‖a s‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)) := hv.norm.pow 2
  have hnorm' : Tendsto (fun s : ℝ => ‖a s‖ ^ 2) atTop (𝓝 E) := by
    have h := hlim.sub hX
    rw [sub_zero] at h
    refine h.congr fun s => ?_
    unfold J
    ring
  exact tendsto_nhds_unique hnorm hnorm'

/-- **Lemma 5.1** of the paper. The pairs `(a_s, b_s)` are indexed by real `s ≥ 0`, and the
finite convex combinations of the pairs are the points of their convex hull in `H × H`. -/
theorem lemma_5_1 [CompleteSpace H] (a b : ℝ → H) (E : ℝ)
    (hmono : ∀ s t, 0 ≤ s → s ≤ t → J s (a s) (b s) ≤ J t (a t) (b t))
    (hlim : Tendsto (fun t => J t (a t) (b t)) atTop (𝓝 E))
    (hmin : ∀ t, 0 ≤ t →
      ∀ p ∈ convexHull ℝ ((fun s : ℝ => ((a s, b s) : H × H)) '' Set.Ici 0),
        J t (a t) (b t) ≤ J t p.1 p.2) :
    Tendsto (fun s => Real.exp (2 * s) * ‖b s‖) atTop (𝓝 0) ∧
      ∃ v : H, Tendsto a atTop (𝓝 v) ∧ ‖v‖ ^ 2 = E := by
  refine lemma_5_1_core a b E hmono hlim fun t s u ht hs hu => ?_
  have hs' : ((a s, b s) : H × H) ∈
      convexHull ℝ ((fun s : ℝ => ((a s, b s) : H × H)) '' Set.Ici 0) :=
    subset_convexHull ℝ _ ⟨s, hs, rfl⟩
  have hu' : ((a u, b u) : H × H) ∈
      convexHull ℝ ((fun s : ℝ => ((a s, b s) : H × H)) '' Set.Ici 0) :=
    subset_convexHull ℝ _ ⟨u, hu, rfl⟩
  have hmem := (convex_convexHull ℝ _) hs' hu' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h := hmin t ht _ hmem
  simpa using h

end Thurston.Core
