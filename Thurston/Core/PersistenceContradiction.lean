import Mathlib

/-!
# Section 3 (`eq:modulus`) and Section 8 (`sec:persistence`): Cylinder persistence contradiction

Formalization of the Teichmüller ray cylinder-modulus formula (`eq:modulus`, Section 3) and the
cylinder persistence contradiction (`eq:coverage` and `sec:persistence`, Section 8) from
S. van Strien, *The Thurston algorithm for meromorphic and rational maps*
(version 22, 3 December 2026).

Paper outline:
1. Along the Teichmüller ray, a maximal cylinder of constant area `A` and holonomy `(h, v)` has
   modulus `m_C(t) = A / (exp (2t) · h² + exp (-2t) · v²)` (`eq:modulus`).
   - If `h = 0` (vertical), `m_C(t)` grows like `exp (2t)` and tends to `+∞`.
   - If `h ≠ 0` (nonvertical), `m_C` is continuous and tends to `0` as `t → ∞`, hence hits any
     threshold `0 < K < m_C(t₀)` at some later time `t_* > t₀`.
2. Sequential concentration along every sequence `t_n → ∞` upgrades to the real-time limit
   `μ(Σ \ U(t, K)) → 0` as `t → ∞` (`eq:coverage`).
3. If every maximal cylinder is nonvertical, at most `r` cylinders have modulus `> K` at any time,
   distinct maximal cylinders of modulus `≥ K` are disjoint, and `μ(Σ \ U(t, K)) < δ < E / (r + 1)`
   for all `t ≥ t₀`, then some cylinder `C` active at `t₀` carries mass `> (E - δ) / r`, reaches
   modulus `K` at some `t_* > t₀`, and then sits disjoint from `U(t_*, K)`, yielding
   `δ < (E - δ) / r < μ(C) ≤ μ(Σ \ U(t_*, K)) < δ`, a contradiction.
-/

open MeasureTheory Filter Topology

namespace Thurston.Core

/-! ### Part 1: Teichmüller ray cylinder modulus (`eq:modulus`) -/

/-- Modulus along the Teichmüller ray (`eq:modulus`) for a cylinder of area `A` and translation
holonomy `(h, v)`: `m_C(t) = A / (e^{2t} h² + e^{-2t} v²)`. -/
noncomputable def rayModulus (A h v t : ℝ) : ℝ :=
  A / (Real.exp (2 * t) * h ^ 2 + Real.exp (-2 * t) * v ^ 2)

/-- The denominator `e^{2t} h² + e^{-2t} v²` is strictly positive whenever `(h, v) ≠ (0, 0)`. -/
lemma rayModulus_denom_pos (h v : ℝ) (hhv : h ≠ 0 ∨ v ≠ 0) (t : ℝ) :
    0 < Real.exp (2 * t) * h ^ 2 + Real.exp (-2 * t) * v ^ 2 := by
  rcases hhv with hh | hv
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hh))
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hv))

/-- The ray modulus is continuous in `t` whenever `(h, v) ≠ (0, 0)`. -/
theorem rayModulus_continuous (A h v : ℝ) (hhv : h ≠ 0 ∨ v ≠ 0) :
    Continuous (rayModulus A h v) := by
  unfold rayModulus
  refine continuous_const.div ?_ (fun t => (rayModulus_denom_pos h v hhv t).ne')
  have h1 : Continuous fun t : ℝ => Real.exp (2 * t) * h ^ 2 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
  have h2 : Continuous fun t : ℝ => Real.exp (-2 * t) * v ^ 2 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
  exact h1.add h2

/-- A nonvertical cylinder (`h ≠ 0`) has ray modulus tending to `0` as `t → ∞`. -/
theorem rayModulus_tendsto_zero_of_nonvertical (A h v : ℝ) (hh : h ≠ 0) :
    Tendsto (rayModulus A h v) atTop (nhds 0) := by
  unfold rayModulus
  have hexp : Tendsto (fun t : ℝ => Real.exp (2 * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hlead : Tendsto (fun t : ℝ => Real.exp (2 * t) * h ^ 2) atTop atTop :=
    hexp.atTop_mul_const (sq_pos_of_ne_zero hh)
  have hdenom :
      Tendsto (fun t : ℝ => Real.exp (2 * t) * h ^ 2 + Real.exp (-2 * t) * v ^ 2) atTop atTop := by
    refine tendsto_atTop_mono (fun t => ?_) hlead
    linarith [mul_nonneg (Real.exp_pos (-2 * t)).le (sq_nonneg v)]
  exact tendsto_const_nhds.div_atTop hdenom

/-- Any continuous function `f : ℝ → ℝ` tending to `0` at `+∞` with `f t₀ > K > 0` hits `K`
at some strictly later time `t_star > t₀`. -/
theorem exists_hitting_time_of_tendsto_zero {f : ℝ → ℝ} (hf : Continuous f)
    (htend : Tendsto f atTop (nhds 0)) {K t₀ : ℝ} (hK : 0 < K) (hgt : K < f t₀) :
    ∃ t_star > t₀, f t_star = K := by
  have hev : ∀ᶠ t in atTop, f t < K := htend.eventually (Iio_mem_nhds hK)
  rcases eventually_atTop.mp hev with ⟨t₁, ht₁⟩
  set t₂ := max (t₀ + 1) t₁
  have ht₀_lt_t₂ : t₀ < t₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hlt₂ : f t₂ < K := ht₁ t₂ (le_max_right _ _)
  have hmem : K ∈ Set.Icc (f t₂) (f t₀) := ⟨hlt₂.le, hgt.le⟩
  rcases intermediate_value_Icc' ht₀_lt_t₂.le hf.continuousOn hmem with ⟨t_star, ht_mem, hft⟩
  have hne : t_star ≠ t₀ := by
    intro heq
    rw [heq] at hft
    linarith
  exact ⟨t_star, lt_of_le_of_ne ht_mem.1 hne.symm, hft⟩

/-- A nonvertical cylinder (`h ≠ 0`) with modulus `> K > 0` at time `t₀` hits modulus `K` at some
later time `t_star > t₀`. -/
theorem rayModulus_exists_hitting_time (A h v K t₀ : ℝ) (hh : h ≠ 0)
    (hK : 0 < K) (hgt : K < rayModulus A h v t₀) :
    ∃ t_star > t₀, rayModulus A h v t_star = K :=
  exists_hitting_time_of_tendsto_zero
    (rayModulus_continuous A h v (Or.inl hh))
    (rayModulus_tendsto_zero_of_nonvertical A h v hh)
    hK hgt

/-- A vertical cylinder (`h = 0`, `A > 0`, `v ≠ 0`) has ray modulus tending to `+∞` as `t → ∞`. -/
theorem rayModulus_tendsto_atTop_of_vertical (A v : ℝ) (hA : 0 < A) (hv : v ≠ 0) :
    Tendsto (rayModulus A 0 v) atTop atTop := by
  have hrew : rayModulus A 0 v = fun t : ℝ => (A / v ^ 2) * Real.exp (2 * t) := by
    ext t
    unfold rayModulus
    have hneg : Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    rw [hneg]
    field_simp
    ring
  rw [hrew]
  have hexp : Tendsto (fun t : ℝ => Real.exp (2 * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  exact hexp.const_mul_atTop (div_pos hA (sq_pos_of_ne_zero hv))

/-! ### Part 2: Quantifier upgrade from sequential concentration (`eq:coverage`) -/

/-- If along every sequence `t_n → ∞` the value `g (t n)` eventually drops below `δ`, then
`g t < δ` holds for all sufficiently large real times `t`. -/
theorem eventually_lt_of_sequential {g : ℝ → ℝ}
    (hseq : ∀ t : ℕ → ℝ, Tendsto t atTop atTop → ∀ δ₀ > 0, ∃ n, g (t n) < δ₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, g t < δ := by
  by_contra h
  push Not at h
  let seq : ℕ → ℝ := fun n => Classical.choose (h (n : ℝ))
  have hge : ∀ n : ℕ, (n : ℝ) ≤ seq n := fun n => (Classical.choose_spec (h (n : ℝ))).1
  have hval : ∀ n : ℕ, δ ≤ g (seq n) := fun n => (Classical.choose_spec (h (n : ℝ))).2
  have htend : Tendsto seq atTop atTop :=
    tendsto_atTop_mono hge tendsto_natCast_atTop_atTop
  rcases hseq seq htend δ hδ with ⟨n, hn⟩
  linarith [hval n]

/-- **Quantifier upgrade (`eq:coverage`)**: if `g t ≥ 0` and every sequence `t_n → ∞` has a term
with `g (t n) < δ₀` for every `δ₀ > 0`, then `g t → 0` as `t → ∞` in the real parameter `t`. -/
theorem tendsto_coverage_of_sequential {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ g t)
    (hseq : ∀ t : ℕ → ℝ, Tendsto t atTop atTop → ∀ δ₀ > 0, ∃ n, g (t n) < δ₀) :
    Tendsto g atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases eventually_lt_of_sequential hseq hε with ⟨t₀, ht₀⟩
  refine ⟨t₀, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg t)]
  exact ht₀ t ht

/-! ### Part 3: Core measure-theoretic persistence contradiction (`sec:persistence`) -/

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  have h1 : μ (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ (f i) := measure_biUnion_finset_le s f
  have hne : ∑ i ∈ s, μ (f i) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr (fun i _ => measure_lt_top μ (f i))).ne
  calc μ.real (⋃ i ∈ s, f i)
      = (μ (⋃ i ∈ s, f i)).toReal := rfl
    _ ≤ (∑ i ∈ s, μ (f i)).toReal := ENNReal.toReal_mono hne h1
    _ = ∑ i ∈ s, μ.real (f i) :=
        ENNReal.toReal_sum (fun i _ => measure_ne_top μ (f i))

/-- **Cylinder persistence contradiction (`sec:persistence`)**:
on a finite measure space `(Ω, μ)` with total mass `E = μ.real univ > 0`, suppose every maximal
cylinder is nonvertical (`m i` continuous and tending to `0`), at each time `t` at most `r`
cylinders have modulus `> K > 0`, and distinct cylinders of modulus `≥ K` at the same time are
disjoint. Then the complement of the active union cannot have `μ`-mass `< δ < E / (r + 1)` at
all sufficiently late times `t ≥ t₀`. -/
theorem persistence_contradiction
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (hE : 0 < μ.real Set.univ)
    (cyl : ι → Set Ω) (m : ι → ℝ → ℝ)
    (K : ℝ) (hK : 0 < K) (r : ℕ) (δ : ℝ)
    (hδ : δ < μ.real Set.univ / ((r : ℝ) + 1))
    (hnonvert : ∀ i, Continuous (m i) ∧ Tendsto (m i) atTop (nhds 0))
    (active : ℝ → Finset ι)
    (hactive : ∀ t i, i ∈ active t ↔ K < m i t)
    (hcard : ∀ t, (active t).card ≤ r)
    (hdisj : ∀ t i j, i ≠ j → K ≤ m i t → K ≤ m j t → Disjoint (cyl i) (cyl j))
    (hcov : ∃ t₀ : ℝ, ∀ t ≥ t₀, μ.real (Set.univ \ ⋃ i ∈ active t, cyl i) < δ) :
    False := by
  set E := μ.real Set.univ
  rcases hcov with ⟨t₀, ht₀⟩
  have hcov₀ : μ.real (Set.univ \ ⋃ i ∈ active t₀, cyl i) < δ := ht₀ t₀ le_rfl
  -- Total mass is bounded by the active union plus its complement.
  have hunion_cov :
      E ≤ μ.real (⋃ i ∈ active t₀, cyl i) + μ.real (Set.univ \ ⋃ i ∈ active t₀, cyl i) := by
    have hsub : Set.univ ⊆ (⋃ i ∈ active t₀, cyl i) ∪ (Set.univ \ ⋃ i ∈ active t₀, cyl i) := by
      intro x _
      by_cases hx : x ∈ ⋃ i ∈ active t₀, cyl i
      · exact Or.inl hx
      · exact Or.inr ⟨trivial, hx⟩
    calc E ≤ μ.real ((⋃ i ∈ active t₀, cyl i) ∪ (Set.univ \ ⋃ i ∈ active t₀, cyl i)) :=
          measureReal_mono hsub
      _ ≤ μ.real (⋃ i ∈ active t₀, cyl i) + μ.real (Set.univ \ ⋃ i ∈ active t₀, cyl i) :=
          measureReal_union_le _ _
  have hsum_gt : E - δ < ∑ i ∈ active t₀, μ.real (cyl i) := by
    linarith [measureReal_biUnion_finset_le μ (active t₀) cyl]
  -- Since `δ < E / (r + 1) ≤ E`, the active set at `t₀` is nonempty, forcing `r ≥ 1`.
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hδ_lt_E : δ < E := by
    have hle : E / ((r : ℝ) + 1) ≤ E := div_le_self hE.le (by linarith [Nat.cast_nonneg (α := ℝ) r])
    exact lt_of_lt_of_le hδ hle
  have hnonempty : (active t₀).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum_gt
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have hcard_pos : 0 < (active t₀).card := Finset.Nonempty.card_pos hnonempty
    exact Nat.cast_pos.mpr (lt_of_lt_of_le hcard_pos (hcard t₀))
  -- Pigeonhole: some cylinder `c ∈ active t₀` carries mass `> (E - δ) / r`.
  have hex_heavy : ∃ c ∈ active t₀, (E - δ) / (r : ℝ) < μ.real (cyl c) := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ i ∈ active t₀, μ.real (cyl i) ≤ ∑ _i ∈ active t₀, (E - δ) / (r : ℝ) :=
      Finset.sum_le_sum hnone
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hcard_le : ((active t₀).card : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (hcard t₀)
    have hq_nonneg : 0 ≤ (E - δ) / (r : ℝ) := div_nonneg (by linarith) hr_pos.le
    have hmul : ((active t₀).card : ℝ) * ((E - δ) / (r : ℝ)) ≤ (r : ℝ) * ((E - δ) / (r : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard_le hq_nonneg
    have hcancel : (r : ℝ) * ((E - δ) / (r : ℝ)) = E - δ := mul_div_cancel₀ _ hr_pos.ne'
    linarith
  rcases hex_heavy with ⟨c, hc_act, hc_mass⟩
  -- Since `c` is nonvertical, its modulus drops from `> K` at `t₀` to `K` at some `t_star > t₀`.
  have hc_gt : K < m c t₀ := (hactive t₀ c).mp hc_act
  rcases exists_hitting_time_of_tendsto_zero (hnonvert c).1 (hnonvert c).2 hK hc_gt with
    ⟨t_star, ht_star, hm_star⟩
  -- At time `t_star`, `cyl c` is disjoint from every cylinder in `active t_star`.
  have hc_sub : cyl c ⊆ Set.univ \ ⋃ i ∈ active t_star, cyl i := by
    intro x hx
    refine ⟨trivial, ?_⟩
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro j hj_act hxj
    have hj_gt : K < m j t_star := (hactive t_star j).mp hj_act
    have hne : c ≠ j := by
      intro heq
      rw [heq] at hm_star
      linarith
    have hd : Disjoint (cyl c) (cyl j) := hdisj t_star c j hne hm_star.ge hj_gt.le
    exact Set.disjoint_left.mp hd hx hxj
  -- Therefore `δ < (E - δ) / r < μ.real (cyl c) ≤ μ.real (univ \ U(t_star, K)) < δ`.
  have hmass_le : μ.real (cyl c) ≤ μ.real (Set.univ \ ⋃ i ∈ active t_star, cyl i) :=
    measureReal_mono hc_sub
  have hcov_star : μ.real (Set.univ \ ⋃ i ∈ active t_star, cyl i) < δ :=
    ht₀ t_star ht_star.le
  have hδ_lt_quot : δ < (E - δ) / (r : ℝ) := by
    rw [lt_div_iff₀ hr_pos]
    have h1 : δ * ((r : ℝ) + 1) < E := (lt_div_iff₀ hr1_pos).mp hδ
    linarith
  linarith

/-- Corollary of `persistence_contradiction` taking the real-time coverage limit
`μ.real (univ \ U(t, K)) → 0` directly (automatically choosing `δ = E / (2 (r + 1))`). -/
theorem persistence_contradiction_of_tendsto
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (hE : 0 < μ.real Set.univ)
    (cyl : ι → Set Ω) (m : ι → ℝ → ℝ)
    (K : ℝ) (hK : 0 < K) (r : ℕ)
    (hnonvert : ∀ i, Continuous (m i) ∧ Tendsto (m i) atTop (nhds 0))
    (active : ℝ → Finset ι)
    (hactive : ∀ t i, i ∈ active t ↔ K < m i t)
    (hcard : ∀ t, (active t).card ≤ r)
    (hdisj : ∀ t i j, i ≠ j → K ≤ m i t → K ≤ m j t → Disjoint (cyl i) (cyl j))
    (htend : Tendsto
      (fun t => μ.real (Set.univ \ ⋃ i ∈ active t, cyl i)) atTop (nhds 0)) :
    False := by
  set δ := μ.real Set.univ / (2 * ((r : ℝ) + 1))
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < μ.real Set.univ / ((r : ℝ) + 1) := by
    dsimp only [δ]
    rw [div_lt_div_iff₀ (by positivity) hr1_pos]
    nlinarith
  have hcov : ∃ t₀ : ℝ, ∀ t ≥ t₀, μ.real (Set.univ \ ⋃ i ∈ active t, cyl i) < δ :=
    eventually_atTop.mp (htend.eventually (Iio_mem_nhds hδ_pos))
  exact persistence_contradiction μ hE cyl m K hK r δ hδ_lt hnonvert active hactive hcard hdisj hcov

/-- Specialization of `persistence_contradiction_of_tendsto` to cylinders whose moduli follow the
Teichmüller ray formula `rayModulus (A i) (h i) (v i)` with no vertical cylinders (`h i ≠ 0`). -/
theorem persistence_contradiction_rayModulus
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (hE : 0 < μ.real Set.univ)
    (cyl : ι → Set Ω) (A h v : ι → ℝ)
    (hh : ∀ i, h i ≠ 0)
    (K : ℝ) (hK : 0 < K) (r : ℕ)
    (active : ℝ → Finset ι)
    (hactive : ∀ t i, i ∈ active t ↔ K < rayModulus (A i) (h i) (v i) t)
    (hcard : ∀ t, (active t).card ≤ r)
    (hdisj : ∀ t i j, i ≠ j →
      K ≤ rayModulus (A i) (h i) (v i) t →
      K ≤ rayModulus (A j) (h j) (v j) t → Disjoint (cyl i) (cyl j))
    (htend : Tendsto
      (fun t => μ.real (Set.univ \ ⋃ i ∈ active t, cyl i)) atTop (nhds 0)) :
    False :=
  persistence_contradiction_of_tendsto μ hE cyl (fun i => rayModulus (A i) (h i) (v i))
    K hK r
    (fun i => ⟨rayModulus_continuous (A i) (h i) (v i) (Or.inl (hh i)),
      rayModulus_tendsto_zero_of_nonvertical (A i) (h i) (v i) (hh i)⟩)
    active hactive hcard hdisj htend

/-- End-to-end Section 8 contradiction combining the ray modulus formula (`eq:modulus`), the
sequential-to-real-time quantifier upgrade (`eq:coverage`), and cylinder persistence. -/
theorem persistence_contradiction_rayModulus_of_sequential
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (hE : 0 < μ.real Set.univ)
    (cyl : ι → Set Ω) (A h v : ι → ℝ)
    (hh : ∀ i, h i ≠ 0)
    (K : ℝ) (hK : 0 < K) (r : ℕ)
    (active : ℝ → Finset ι)
    (hactive : ∀ t i, i ∈ active t ↔ K < rayModulus (A i) (h i) (v i) t)
    (hcard : ∀ t, (active t).card ≤ r)
    (hdisj : ∀ t i j, i ≠ j →
      K ≤ rayModulus (A i) (h i) (v i) t →
      K ≤ rayModulus (A j) (h j) (v j) t → Disjoint (cyl i) (cyl j))
    (hseq : ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      ∀ δ₀ > 0, ∃ n, μ.real (Set.univ \ ⋃ i ∈ active (t n), cyl i) < δ₀) :
    False :=
  persistence_contradiction_rayModulus μ hE cyl A h v hh K hK r active hactive hcard hdisj
    (tendsto_coverage_of_sequential (fun _ => measureReal_nonneg) hseq)

end Thurston.Core
