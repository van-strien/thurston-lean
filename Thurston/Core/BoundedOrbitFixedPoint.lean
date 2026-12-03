import Mathlib

/-!
# Proposition 2.9 (`prop:reduction`): Reduction to an unbounded orbit

Formalization of Proposition 2.9 from S. van Strien,
*The Thurston algorithm for meromorphic and rational maps* (version 22, 3 December 2026):

Let `T` be a complete metric space and `σ : T → T` a nonexpanding self-map such that some
iterate `σ^[N₀]` (`N₀ ≥ 1`) is uniformly contracting on every closed ball. Then:

1. **Step-contraction Cauchy criterion (`cauchySeq_of_step_contraction`)**:
   Any sequence whose step distances satisfy `δ (n + N₀) ≤ λ * δ n` with `0 ≤ λ < 1` is Cauchy.
2. **Bounded orbit yields a fixed point (`exists_fixedPoint_of_bounded_orbit_ball_contraction`)**:
   If `σ` has a bounded orbit, that orbit is Cauchy and converges to a fixed point `x_*`.
3. **Uniqueness (`fixedPoint_unique_of_ball_contraction`)**:
   `σ` has at most one fixed point.
4. **Global convergence (`tendsto_iterate_fixedPoint_of_ball_contraction`)**:
   If `σ x_* = x_*`, then every closed ball around `x_*` is forward-invariant, `σ^[j * N₀] y → x_*`
   geometrically, and nonexpansion yields `σ^[n] y → x_*` for every `y : T`.
5. **Main theorem & contrapositive (`prop_reduction_bounded_orbit`,
   `unbounded_orbit_of_no_fixedPoint`)**:
   If some orbit is bounded, `σ` has a unique fixed point to which every orbit converges;
   equivalently, if `σ` has no fixed point, every orbit is unbounded.
6. **Proper-space strict contraction (`properSpace_strict_contraction_bounded_orbit`)**:
   In a proper metric space, strict distance decrease `dist (σ x) (σ y) < dist x y` (`x ≠ y`)
   with a bounded orbit already implies a unique fixed point and global convergence of every orbit.
-/

open Filter Topology

namespace Thurston.Core

section BallContraction

variable {T : Type*} [MetricSpace T]

/-- Iterates of a nonexpanding self-map are nonexpanding. -/
lemma dist_iterate_le_of_nonexpansive {σ : T → T}
    (hnonexp : ∀ u v, dist (σ u) (σ v) ≤ dist u v) :
    ∀ (n : ℕ) (u v : T), dist (σ^[n] u) (σ^[n] v) ≤ dist u v
  | 0, _, _ => le_rfl
  | n + 1, u, v => by
    simp only [Function.iterate_succ_apply']
    exact (hnonexp _ _).trans (dist_iterate_le_of_nonexpansive hnonexp n u v)

private lemma step_contraction_iter {δ : ℕ → ℝ} {N₀ : ℕ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hstep : ∀ n, δ (n + N₀) ≤ lam * δ n) :
    ∀ q r, δ (q * N₀ + r) ≤ lam ^ q * δ r
  | 0, r => by simp
  | q + 1, r => by
    have hidx : (q + 1) * N₀ + r = (q * N₀ + r) + N₀ := by ring
    rw [hidx, pow_succ']
    calc
      δ ((q * N₀ + r) + N₀) ≤ lam * δ (q * N₀ + r) := hstep _
      _ ≤ lam * (lam ^ q * δ r) :=
          mul_le_mul_of_nonneg_left (step_contraction_iter hlam0 hstep q r) hlam0
      _ = lam * lam ^ q * δ r := by ring

private lemma sum_range_mul_eq {f : ℕ → ℝ} (K N₀ : ℕ) :
    ∑ n ∈ Finset.range (K * N₀), f n =
      ∑ q ∈ Finset.range K, ∑ r ∈ Finset.range N₀, f (q * N₀ + r) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- **Step-contraction Cauchy criterion**: if `δ n = dist (x n) (x (n + 1))` satisfies
`δ (n + N₀) ≤ lam * δ n` with `0 < N₀` and `0 ≤ lam < 1`, then `x` is a Cauchy sequence. -/
theorem cauchySeq_of_step_contraction
    {x : ℕ → T} {N₀ : ℕ} {lam : ℝ}
    (hN₀ : 0 < N₀) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hstep : ∀ n, dist (x (n + N₀)) (x (n + N₀ + 1)) ≤ lam * dist (x n) (x (n + 1))) :
    CauchySeq x := by
  refine cauchySeq_of_summable_dist ?_
  set M : ℝ := ∑ r ∈ Finset.range N₀, dist (x r) (x (r + 1))
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun r _ => dist_nonneg
  have hgeom : Summable fun q : ℕ => lam ^ q := summable_geometric_of_lt_one hlam0 hlam1
  refine summable_of_sum_range_le (c := (∑' q : ℕ, lam ^ q) * M) (fun n => dist_nonneg) ?_
  intro K
  have hle_mul : K ≤ K * N₀ := Nat.le_mul_of_pos_right K hN₀
  calc
    ∑ n ∈ Finset.range K, dist (x n) (x (n + 1))
        ≤ ∑ n ∈ Finset.range (K * N₀), dist (x n) (x (n + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle_mul)
            fun _ _ _ => dist_nonneg
    _ = ∑ q ∈ Finset.range K, ∑ r ∈ Finset.range N₀,
          dist (x (q * N₀ + r)) (x (q * N₀ + r + 1)) := sum_range_mul_eq K N₀
    _ ≤ ∑ q ∈ Finset.range K, ∑ r ∈ Finset.range N₀,
          lam ^ q * dist (x r) (x (r + 1)) := by
          refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => ?_
          exact step_contraction_iter (δ := fun n => dist (x n) (x (n + 1))) hlam0 hstep q r
    _ = (∑ q ∈ Finset.range K, lam ^ q) * M := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
    _ ≤ (∑' q : ℕ, lam ^ q) * M :=
          mul_le_mul_of_nonneg_right
            (hgeom.sum_le_tsum (Finset.range K) fun q _ => pow_nonneg hlam0 q) hM0

/-- If `σ` is nonexpanding, `σ^[N₀]` contracts uniformly on every closed ball, and `x₀` has a
bounded orbit in a complete metric space, then `σ` has a fixed point (the limit of `σ^[n] x₀`). -/
theorem exists_fixedPoint_of_bounded_orbit_ball_contraction
    [CompleteSpace T] {σ : T → T} {N₀ : ℕ}
    (hnonexp : ∀ u v, dist (σ u) (σ v) ≤ dist u v)
    (hN₀ : 0 < N₀)
    (hball : ∀ (c : T) (R : ℝ), ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧
      ∀ u ∈ Metric.closedBall c R, ∀ v ∈ Metric.closedBall c R,
        dist (σ^[N₀] u) (σ^[N₀] v) ≤ lam * dist u v)
    {x₀ : T} (hbounded : Bornology.IsBounded (Set.range fun n : ℕ => σ^[n] x₀)) :
    ∃ x_star : T, σ x_star = x_star ∧ Tendsto (fun n : ℕ => σ^[n] x₀) atTop (𝓝 x_star) := by
  obtain ⟨R, hR⟩ := hbounded.subset_closedBall x₀
  obtain ⟨lam, hlam0, hlam1, hcontr⟩ := hball x₀ R
  have horb : ∀ n : ℕ, σ^[n] x₀ ∈ Metric.closedBall x₀ R := fun n => hR ⟨n, rfl⟩
  have hstep : ∀ n : ℕ,
      dist (σ^[n + N₀] x₀) (σ^[n + N₀ + 1] x₀) ≤ lam * dist (σ^[n] x₀) (σ^[n + 1] x₀) := by
    intro n
    have h1 : σ^[n + N₀] x₀ = σ^[N₀] (σ^[n] x₀) := by
      rw [Nat.add_comm, Function.iterate_add_apply]
    have h2 : σ^[n + N₀ + 1] x₀ = σ^[N₀] (σ^[n + 1] x₀) := by
      have : n + N₀ + 1 = N₀ + (n + 1) := by omega
      rw [this, Function.iterate_add_apply]
    rw [h1, h2]
    exact hcontr (σ^[n] x₀) (horb n) (σ^[n + 1] x₀) (horb (n + 1))
  have hcauchy : CauchySeq (fun n : ℕ => σ^[n] x₀) :=
    cauchySeq_of_step_contraction hN₀ hlam0 hlam1 hstep
  obtain ⟨x_star, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcont : Continuous σ :=
    (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using hnonexp)).continuous
  have hlim_σ : Tendsto (fun n : ℕ => σ (σ^[n] x₀)) atTop (𝓝 (σ x_star)) :=
    (hcont.tendsto x_star).comp hx_lim
  have hlim_shift : Tendsto (fun n : ℕ => σ (σ^[n] x₀)) atTop (𝓝 x_star) := by
    have hshift : Tendsto (fun n : ℕ => σ^[n + 1] x₀) atTop (𝓝 x_star) :=
      (tendsto_add_atTop_iff_nat 1).mpr hx_lim
    simpa [Function.iterate_succ_apply'] using hshift
  exact ⟨x_star, tendsto_nhds_unique hlim_σ hlim_shift, hx_lim⟩

/-- Uniqueness of fixed points under ball contraction of an iterate `σ^[N₀]`. -/
theorem fixedPoint_unique_of_ball_contraction
    {σ : T → T} {N₀ : ℕ}
    (hball : ∀ (c : T) (R : ℝ), ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧
      ∀ u ∈ Metric.closedBall c R, ∀ v ∈ Metric.closedBall c R,
        dist (σ^[N₀] u) (σ^[N₀] v) ≤ lam * dist u v)
    {x_star y : T} (hx : σ x_star = x_star) (hy : σ y = y) :
    y = x_star := by
  obtain ⟨lam, _, hlam1, hcontr⟩ := hball x_star (dist y x_star)
  have hx_mem : x_star ∈ Metric.closedBall x_star (dist y x_star) := by
    simp [Metric.mem_closedBall, dist_nonneg]
  have hy_mem : y ∈ Metric.closedBall x_star (dist y x_star) := by
    simp [Metric.mem_closedBall]
  have hle := hcontr y hy_mem x_star hx_mem
  rw [Function.iterate_fixed hy N₀, Function.iterate_fixed hx N₀] at hle
  have hzero : dist y x_star = 0 := by nlinarith [dist_nonneg (x := y) (y := x_star)]
  exact dist_eq_zero.mp hzero

/-- Global convergence of every orbit to a fixed point `x_*`: the closed ball of radius
`dist y x_*` around `x_*` is forward-invariant under `σ`, `σ^[j * N₀] y` contracts geometrically
toward `x_*`, and nonexpansion handles the intermediate steps `r < N₀`. -/
theorem tendsto_iterate_fixedPoint_of_ball_contraction
    {σ : T → T} {N₀ : ℕ}
    (hnonexp : ∀ u v, dist (σ u) (σ v) ≤ dist u v)
    (hN₀ : 0 < N₀)
    (hball : ∀ (c : T) (R : ℝ), ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧
      ∀ u ∈ Metric.closedBall c R, ∀ v ∈ Metric.closedBall c R,
        dist (σ^[N₀] u) (σ^[N₀] v) ≤ lam * dist u v)
    {x_star : T} (hx : σ x_star = x_star) (y : T) :
    Tendsto (fun n : ℕ => σ^[n] y) atTop (𝓝 x_star) := by
  set R : ℝ := dist y x_star
  have hinv : ∀ n : ℕ, σ^[n] y ∈ Metric.closedBall x_star R := by
    intro n
    rw [Metric.mem_closedBall]
    simpa [Function.iterate_fixed hx n] using
      dist_iterate_le_of_nonexpansive hnonexp n y x_star
  have hx_mem : x_star ∈ Metric.closedBall x_star R := by
    simp [Metric.mem_closedBall, R, dist_nonneg]
  obtain ⟨lam, hlam0, hlam1, hcontr⟩ := hball x_star R
  have hgeom_step : ∀ j : ℕ, dist (σ^[j * N₀] y) x_star ≤ lam ^ j * R := by
    intro j
    induction j with
    | zero => simp [R]
    | succ j ih =>
      have hidx : (j + 1) * N₀ = N₀ + j * N₀ := by ring
      rw [hidx, Function.iterate_add_apply, pow_succ']
      calc
        dist (σ^[N₀] (σ^[j * N₀] y)) x_star
            = dist (σ^[N₀] (σ^[j * N₀] y)) (σ^[N₀] x_star) := by
              rw [Function.iterate_fixed hx N₀]
        _ ≤ lam * dist (σ^[j * N₀] y) x_star := hcontr _ (hinv (j * N₀)) x_star hx_mem
        _ ≤ lam * (lam ^ j * R) := mul_le_mul_of_nonneg_left ih hlam0
        _ = lam * lam ^ j * R := by ring
  have hdist_le : ∀ n : ℕ, dist (σ^[n] y) x_star ≤ lam ^ (n / N₀) * R := by
    intro n
    have hsplit : n = n % N₀ + (n / N₀) * N₀ := by
      rw [Nat.mul_comm, Nat.add_comm]
      exact (Nat.div_add_mod n N₀).symm
    conv_lhs => rw [hsplit, Function.iterate_add_apply]
    calc
      dist (σ^[n % N₀] (σ^[(n / N₀) * N₀] y)) x_star
          = dist (σ^[n % N₀] (σ^[(n / N₀) * N₀] y)) (σ^[n % N₀] x_star) := by
            rw [Function.iterate_fixed hx (n % N₀)]
      _ ≤ dist (σ^[(n / N₀) * N₀] y) x_star :=
            dist_iterate_le_of_nonexpansive hnonexp (n % N₀) _ _
      _ ≤ lam ^ (n / N₀) * R := hgeom_step (n / N₀)
  have hdiv : Tendsto (fun n : ℕ => n / N₀) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b * N₀, fun n hn => (Nat.le_div_iff_mul_le hN₀).mpr hn⟩
  have hupper : Tendsto (fun n : ℕ => lam ^ (n / N₀) * R) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => lam ^ (n / N₀)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).comp hdiv
    simpa using hpow.mul_const R
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) hdist_le hupper

/-- **Proposition 2.9 (`prop:reduction`, Reduction to an unbounded orbit)**:
If `σ` is nonexpanding on a complete metric space, `σ^[N₀]` (`N₀ > 0`) contracts uniformly on
every closed ball, and some orbit is bounded, then `σ` has a unique fixed point `x_*` and every
orbit converges to `x_*`. -/
theorem prop_reduction_bounded_orbit
    [CompleteSpace T] {σ : T → T} {N₀ : ℕ}
    (hnonexp : ∀ u v, dist (σ u) (σ v) ≤ dist u v)
    (hN₀ : 0 < N₀)
    (hball : ∀ (c : T) (R : ℝ), ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧
      ∀ u ∈ Metric.closedBall c R, ∀ v ∈ Metric.closedBall c R,
        dist (σ^[N₀] u) (σ^[N₀] v) ≤ lam * dist u v)
    (hbounded : ∃ x₀ : T, Bornology.IsBounded (Set.range fun n : ℕ => σ^[n] x₀)) :
    ∃ x_star : T, σ x_star = x_star ∧
      (∀ z : T, σ z = z → z = x_star) ∧
      (∀ y : T, Tendsto (fun n : ℕ => σ^[n] y) atTop (𝓝 x_star)) := by
  obtain ⟨x₀, hx₀⟩ := hbounded
  obtain ⟨x_star, hx_fix, _⟩ :=
    exists_fixedPoint_of_bounded_orbit_ball_contraction hnonexp hN₀ hball hx₀
  exact ⟨x_star, hx_fix,
    fun z hz => fixedPoint_unique_of_ball_contraction hball hx_fix hz,
    fun y => tendsto_iterate_fixedPoint_of_ball_contraction hnonexp hN₀ hball hx_fix y⟩

/-- **Contrapositive of Proposition 2.9**: if `σ` has no fixed point, every orbit is unbounded. -/
theorem unbounded_orbit_of_no_fixedPoint
    [CompleteSpace T] {σ : T → T} {N₀ : ℕ}
    (hnonexp : ∀ u v, dist (σ u) (σ v) ≤ dist u v)
    (hN₀ : 0 < N₀)
    (hball : ∀ (c : T) (R : ℝ), ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧
      ∀ u ∈ Metric.closedBall c R, ∀ v ∈ Metric.closedBall c R,
        dist (σ^[N₀] u) (σ^[N₀] v) ≤ lam * dist u v)
    (hnofix : ∀ x : T, σ x ≠ x) :
    ∀ x₀ : T, ¬ Bornology.IsBounded (Set.range fun n : ℕ => σ^[n] x₀) := by
  intro x₀ hbounded
  obtain ⟨x_star, hx_fix, _, _⟩ :=
    prop_reduction_bounded_orbit hnonexp hN₀ hball ⟨x₀, hbounded⟩
  exact hnofix x_star hx_fix

end BallContraction

section ProperStrictContraction

/-- **Proper-space strict contraction corollary** (covering the non-uniform strict distance decrease
case): on a proper metric space `T`, if `σ` strictly decreases distances between distinct points
and has a bounded orbit, then `σ` has a unique fixed point `x_*` and every orbit converges to
`x_*`. -/
theorem properSpace_strict_contraction_bounded_orbit
    {T : Type*} [MetricSpace T] [ProperSpace T]
    {σ : T → T}
    (hstrict : ∀ x y, x ≠ y → dist (σ x) (σ y) < dist x y)
    (hbounded : ∃ x₀ : T, Bornology.IsBounded (Set.range fun n : ℕ => σ^[n] x₀)) :
    ∃ x_star : T, σ x_star = x_star ∧
      (∀ z : T, σ z = z → z = x_star) ∧
      (∀ y : T, Tendsto (fun n : ℕ => σ^[n] y) atTop (𝓝 x_star)) := by
  have hnonexp : ∀ x y, dist (σ x) (σ y) ≤ dist x y := fun x y => by
    by_cases h : x = y
    · subst h; simp
    · exact (hstrict x y h).le
  have hcont : Continuous σ :=
    (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using hnonexp)).continuous
  obtain ⟨x₀, hx₀⟩ := hbounded
  have hcompact : IsCompact (closure (Set.range fun n : ℕ => σ^[n] x₀)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hx₀.closure
  have hne : (closure (Set.range fun n : ℕ => σ^[n] x₀)).Nonempty :=
    ⟨x₀, subset_closure ⟨0, rfl⟩⟩
  have hmaps : Set.MapsTo σ (closure (Set.range fun n : ℕ => σ^[n] x₀))
      (closure (Set.range fun n : ℕ => σ^[n] x₀)) := by
    refine Set.MapsTo.closure ?_ hcont
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, Function.iterate_succ_apply' σ n x₀⟩
  obtain ⟨x_star, hx_mem, hmin⟩ :=
    hcompact.exists_isMinOn hne (continuous_id.dist hcont).continuousOn
  have hx_fix : σ x_star = x_star := by
    by_contra hmoved
    have hlt : dist (σ x_star) (σ (σ x_star)) < dist x_star (σ x_star) :=
      hstrict x_star (σ x_star) (Ne.symm hmoved)
    exact absurd hlt (not_lt.mpr (hmin (hmaps hx_mem)))
  have huniq : ∀ z : T, σ z = z → z = x_star := by
    intro z hz
    by_contra hne_z
    have hlt := hstrict z x_star hne_z
    rw [hz, hx_fix] at hlt
    exact lt_irrefl _ hlt
  refine ⟨x_star, hx_fix, huniq, fun y => ?_⟩
  set a : ℕ → ℝ := fun n => dist (σ^[n] y) x_star
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun n => by
    calc
      dist (σ^[n + 1] y) x_star
          = dist (σ (σ^[n] y)) (σ x_star) := by rw [Function.iterate_succ_apply', hx_fix]
      _ ≤ dist (σ^[n] y) x_star := hnonexp _ _
  have ha_bdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  have ha_lim : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf ha_anti ha_bdd
  have hball_mem : ∀ n : ℕ, σ^[n] y ∈ Metric.closedBall x_star (dist y x_star) := fun n => by
    rw [Metric.mem_closedBall]
    simpa [Function.iterate_fixed hx_fix n] using
      dist_iterate_le_of_nonexpansive hnonexp n y x_star
  obtain ⟨z, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall x_star (dist y x_star)).tendsto_subseq hball_mem
  have hz_dist : dist z x_star = ⨅ n, a n := by
    have h1 : Tendsto (fun n => a (φ n)) atTop (𝓝 (dist z x_star)) :=
      (continuous_id.dist continuous_const).continuousAt.tendsto.comp hφ_lim
    have h2 : Tendsto (fun n => a (φ n)) atTop (𝓝 (⨅ n, a n)) :=
      ha_lim.comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hσz_dist : dist (σ z) x_star = ⨅ n, a n := by
    have h1 : Tendsto (fun n => a (φ n + 1)) atTop (𝓝 (dist (σ z) x_star)) := by
      have hsub : Tendsto (fun n => σ (σ^[φ n] y)) atTop (𝓝 (σ z)) :=
        (hcont.tendsto z).comp hφ_lim
      simpa [a, Function.iterate_succ_apply', Function.comp_def] using
        (continuous_id.dist continuous_const).continuousAt.tendsto.comp hsub
    have h2 : Tendsto (fun n => a (φ n + 1)) atTop (𝓝 (⨅ n, a n)) :=
      ha_lim.comp (tendsto_atTop_mono (fun n => Nat.le_succ (φ n)) hφ_mono.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  have hz_eq : z = x_star := by
    by_contra hne_z
    have hlt := hstrict z x_star hne_z
    rw [hx_fix, hσz_dist, hz_dist] at hlt
    exact lt_irrefl _ hlt
  have hinf_zero : (⨅ n, a n) = 0 := by
    rw [← hz_dist, hz_eq, dist_self]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [a, hinf_zero] using ha_lim

end ProperStrictContraction

section SanityCheck

/-- Sanity check exercising `N₀ = 2`: `σ (u, v) = (v / 2, u)` on `ℝ × ℝ` is nonexpanding
(not strictly contracting at step 1), while `σ^[2] (u, v) = (u / 2, v / 2)` contracts by `1 / 2`
globally. Thus `(0, 0)` is the unique fixed point and every orbit converges to `(0, 0)`. -/
example :
    ∃ x_star : ℝ × ℝ,
      (fun p : ℝ × ℝ => (p.2 / 2, p.1)) x_star = x_star ∧
      (∀ z : ℝ × ℝ, (fun p : ℝ × ℝ => (p.2 / 2, p.1)) z = z → z = x_star) ∧
      (∀ y : ℝ × ℝ,
        Tendsto (fun n : ℕ => (fun p : ℝ × ℝ => (p.2 / 2, p.1))^[n] y) atTop (𝓝 x_star)) := by
  let σ : ℝ × ℝ → ℝ × ℝ := fun p => (p.2 / 2, p.1)
  have hnonexp : ∀ u v : ℝ × ℝ, dist (σ u) (σ v) ≤ dist u v := fun u v => by
    simp only [σ, Prod.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_two]
    exact max_le (le_trans (half_le_self (abs_nonneg _)) (le_max_right _ _)) (le_max_left _ _)
  have hball : ∀ (c : ℝ × ℝ) (R : ℝ), ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧
      ∀ u ∈ Metric.closedBall c R, ∀ v ∈ Metric.closedBall c R,
        dist (σ^[2] u) (σ^[2] v) ≤ lam * dist u v := fun _ _ => by
    refine ⟨1 / 2, by norm_num, by norm_num, fun u _ v _ => ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, σ, Prod.dist_eq,
      Real.dist_eq, ← sub_div, abs_div, abs_two]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, mul_comm _ (2 : ℝ)⁻¹,
      ← mul_max_of_nonneg _ _ (by positivity)]
    norm_num
  have hfix0 : σ (0, 0) = (0, 0) := by simp [σ]
  have hbdd : Bornology.IsBounded (Set.range fun n : ℕ => σ^[n] (0, 0)) :=
    (Set.finite_singleton ((0 : ℝ), (0 : ℝ))).isBounded.subset (by
      rintro _ ⟨n, rfl⟩
      simp [Function.iterate_fixed hfix0 n])
  exact prop_reduction_bounded_orbit hnonexp (by norm_num) hball ⟨(0, 0), hbdd⟩

end SanityCheck

end Thurston.Core
