import Mathlib

/-!
# Theorem 12.1 (`thm:ep-qr`, Part 2): Hyperbolic circumcenter uniqueness and measurable selection

Formalization of the circumcenter uniqueness, isometry equivariance, and measurable first-index
selection arguments in Theorem 12.1 (`thm:ep-qr`) from S. van Strien,
*The Thurston algorithm for meromorphic and rational maps* (version 22, 3 December 2026).

Here we prove:
1. **Circumcenter uniqueness, existence, and isometry equivariance** on a domain `B` satisfying
   strict midpoint convexity of squared distance (`StrictMidpointSqConvex B`, which holds with
   `c = 1/4` in any CAT(0) space, verified concretely for convex subsets of real inner product
   spaces).
2. **Tail circumradius `tailRadius J x = limsup_n dist x (J n)`**: `1`-Lipschitz continuity,
   tail-shift invariance, measurability in `ω`, strict midpoint squared-distance convexity, and
   unique isometry-equivariant tail circumcenters.
3. **Measurable first-index selection** from a countable dense subset of a compact metric space,
   yielding measurability of any unique minimizer of a Carathéodory radius function and in
   particular measurability of the unique tail circumcenter.
-/

open Filter Topology MeasureTheory Set

namespace Thurston.Core

/-! ### Part 1: Circumcenter uniqueness, existence, and isometry equivariance -/

/-- Strict midpoint convexity of squared distance on a domain `B` with constant `c > 0`:
for any `x, y ∈ B`, there exists `m ∈ B` with
`d(m, w)² ≤ (d(x, w)² + d(y, w)²) / 2 - c · d(x, y)²` for all `w ∈ B`. -/
def StrictMidpointSqConvex {X : Type*} [MetricSpace X] (B : Set X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x ∈ B, ∀ y ∈ B, ∃ m ∈ B,
    ∀ w ∈ B, dist m w ^ 2 ≤ (dist x w ^ 2 + dist y w ^ 2) / 2 - c * dist x y ^ 2

/-- Any convex subset of a real inner product space (e.g. Euclidean or Hilbert space) satisfies
`StrictMidpointSqConvex` with constant `c = 1 / 4` and midpoint `(x + y) / 2`. -/
theorem strictMidpointSqConvex_of_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : Set E} (hB : Convex ℝ B) :
    StrictMidpointSqConvex B := by
  refine ⟨1 / 4, by norm_num, fun x hx y hy =>
    ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y,
      hB hx hy (by norm_num) (by norm_num) (by norm_num), fun w _ => ?_⟩⟩
  have hpar := parallelogram_law_with_norm ℝ (x - w) (y - w)
  have h1 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - w = (1 / 2 : ℝ) • ((x - w) + (y - w)) := by
    module
  have h2 : (x - w) - (y - w) = x - y := by abel
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [h2] at hpar
  nlinarith

/-- The circumradius of a subset `K` measured from `x`: `sup_{w ∈ K} dist x w`. -/
noncomputable def circRadius {X : Type*} [MetricSpace X] (K : Set X) (x : X) : ℝ :=
  sSup ((fun w => dist x w) '' K)

private lemma bddAbove_dist_image {X : Type*} [MetricSpace X] {K : Set X}
    (hK : Bornology.IsBounded K) (x : X) : BddAbove ((fun w => dist x w) '' K) := by
  rcases hK.subset_closedBall x with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  change dist x w ≤ r
  rw [dist_comm]
  exact hr hw

lemma dist_le_circRadius {X : Type*} [MetricSpace X] {K : Set X}
    (hK : Bornology.IsBounded K) {w : X} (hw : w ∈ K) (x : X) :
    dist x w ≤ circRadius K x :=
  le_csSup (bddAbove_dist_image hK x) ⟨w, hw, rfl⟩

lemma circRadius_nonneg {X : Type*} [MetricSpace X] {K : Set X}
    (hne : K.Nonempty) (hK : Bornology.IsBounded K) (x : X) : 0 ≤ circRadius K x :=
  let ⟨_, hw⟩ := hne; le_trans dist_nonneg (dist_le_circRadius hK hw x)

/-- For a nonempty bounded set `K`, `circRadius K` is `1`-Lipschitz. -/
theorem lipschitzWith_circRadius {X : Type*} [MetricSpace X] {K : Set X}
    (hne : K.Nonempty) (hK : Bornology.IsBounded K) : LipschitzWith 1 (circRadius K) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  have hstep : ∀ a b : X, circRadius K a - circRadius K b ≤ dist a b := fun a b => by
    have hle : circRadius K a ≤ dist a b + circRadius K b := csSup_le (hne.image _) <| by
      rintro _ ⟨w, hw, rfl⟩
      linarith [dist_triangle a b w, dist_le_circRadius hK hw b]
    linarith
  exact ⟨hstep x y, by rw [dist_comm]; exact hstep y x⟩

/-- Strict midpoint squared-distance inequality transfers to `circRadius K`. -/
lemma circRadius_sq_midpoint_le {X : Type*} [MetricSpace X] {B K : Set X}
    (hKB : K ⊆ B) (hne : K.Nonempty) (hK : Bornology.IsBounded K) {c : ℝ} {x y m : X}
    (hmid : ∀ w ∈ B, dist m w ^ 2 ≤ (dist x w ^ 2 + dist y w ^ 2) / 2 - c * dist x y ^ 2) :
    circRadius K m ^ 2 ≤
      (circRadius K x ^ 2 + circRadius K y ^ 2) / 2 - c * dist x y ^ 2 := by
  set M := (circRadius K x ^ 2 + circRadius K y ^ 2) / 2 - c * dist x y ^ 2
  have hpt : ∀ w ∈ K, dist m w ^ 2 ≤ M := fun w hw => by
    have h1 := hmid w (hKB hw)
    have h2 : dist x w ^ 2 ≤ circRadius K x ^ 2 :=
      sq_le_sq' (by linarith [dist_nonneg (x := x) (y := w), circRadius_nonneg hne hK x])
        (dist_le_circRadius hK hw x)
    have h3 : dist y w ^ 2 ≤ circRadius K y ^ 2 :=
      sq_le_sq' (by linarith [dist_nonneg (x := y) (y := w), circRadius_nonneg hne hK y])
        (dist_le_circRadius hK hw y)
    dsimp only [M]; linarith
  have hM : 0 ≤ M := let ⟨w, hw⟩ := hne; le_trans (sq_nonneg _) (hpt w hw)
  have hle : circRadius K m ≤ Real.sqrt M := csSup_le (hne.image _) <| by
    rintro _ ⟨w, hw, rfl⟩; exact Real.le_sqrt_of_sq_le (hpt w hw)
  have hsq : circRadius K m ^ 2 ≤ Real.sqrt M ^ 2 :=
    sq_le_sq' (by linarith [circRadius_nonneg hne hK m, Real.sqrt_nonneg M]) hle
  rwa [Real.sq_sqrt hM] at hsq

/-- **Circumcenter uniqueness**: under `StrictMidpointSqConvex B`, a nonempty bounded subset `K ⊆ B`
has at most one minimizer of `circRadius K` in `B`. -/
theorem circumcenter_unique {X : Type*} [MetricSpace X] {B K : Set X}
    (hcat0 : StrictMidpointSqConvex B) (hKB : K ⊆ B) (hne : K.Nonempty)
    (hK : Bornology.IsBounded K) {x y : X} (hxB : x ∈ B) (hyB : y ∈ B)
    (hx : ∀ z ∈ B, circRadius K x ≤ circRadius K z)
    (hy : ∀ z ∈ B, circRadius K y ≤ circRadius K z) : x = y := by
  rcases hcat0 with ⟨c, hc, hmid⟩
  rcases hmid x hxB y hyB with ⟨m, hmB, hm⟩
  have hxy : circRadius K x = circRadius K y := le_antisymm (hx y hyB) (hy x hxB)
  have hxm_sq : circRadius K x ^ 2 ≤ circRadius K m ^ 2 :=
    sq_le_sq' (by linarith [circRadius_nonneg hne hK x, circRadius_nonneg hne hK m]) (hx m hmB)
  have hmid_sq := circRadius_sq_midpoint_le hKB hne hK hm
  rw [← hxy] at hmid_sq
  have hdist_sq : dist x y ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hc
  exact dist_eq_zero.mp (by nlinarith [sq_nonneg (dist x y)])

/-- **Circumcenter existence and uniqueness**: on a nonempty compact domain `B` with
`StrictMidpointSqConvex B`, every nonempty subset `K ⊆ B` has a unique circumcenter in `B`. -/
theorem circumcenter_exists_unique {X : Type*} [MetricSpace X] {B K : Set X}
    (hB : IsCompact B) (hBne : B.Nonempty) (hcat0 : StrictMidpointSqConvex B)
    (hKB : K ⊆ B) (hne : K.Nonempty) :
    ∃! x, x ∈ B ∧ ∀ z ∈ B, circRadius K x ≤ circRadius K z := by
  have hK : Bornology.IsBounded K := hB.isBounded.subset hKB
  rcases hB.exists_isMinOn hBne (lipschitzWith_circRadius hne hK).continuous.continuousOn with
    ⟨x, hxB, hxmin⟩
  exact ⟨x, ⟨hxB, fun z hz => hxmin hz⟩, fun y ⟨hyB, hymin⟩ =>
    circumcenter_unique hcat0 hKB hne hK hyB hxB hymin (fun z hz => hxmin hz)⟩

lemma circRadius_image_isometry {Y X : Type*} [MetricSpace Y] [MetricSpace X]
    (φ : Y ≃ᵢ X) (K : Set Y) (x : Y) : circRadius (φ '' K) (φ x) = circRadius K x := by
  unfold circRadius; congr 1; ext r
  simp only [mem_image, exists_exists_and_eq_and, φ.dist_eq]

/-- **Isometry equivariance of circumcenters**: an isometry `φ : Y ≃ᵢ X` mapping `B'` onto `B`
sends the circumcenter of `K ⊆ B'` to the unique circumcenter of `φ '' K ⊆ B`. -/
theorem circumcenter_isometry_equivariant {Y X : Type*} [MetricSpace Y] [MetricSpace X]
    {B' : Set Y} {B : Set X} {K : Set Y} (φ : Y ≃ᵢ X) (hφB : φ '' B' = B)
    (hcat0 : StrictMidpointSqConvex B) (hKB' : K ⊆ B') (hne : K.Nonempty)
    (hK : Bornology.IsBounded K) {x : Y} {y : X}
    (hxB : x ∈ B') (hx : ∀ z ∈ B', circRadius K x ≤ circRadius K z)
    (hyB : y ∈ B) (hy : ∀ z ∈ B, circRadius (φ '' K) y ≤ circRadius (φ '' K) z) : y = φ x := by
  have hφK_sub : φ '' K ⊆ B := by rw [← hφB]; exact image_mono hKB'
  have hφK_bdd : Bornology.IsBounded (φ '' K) := φ.isometry.lipschitzWith.isBounded_image hK
  have hφxB : φ x ∈ B := by rw [← hφB]; exact mem_image_of_mem φ hxB
  refine circumcenter_unique hcat0 hφK_sub (hne.image φ) hφK_bdd hyB hφxB hy fun z hz => ?_
  rw [← hφB] at hz; rcases hz with ⟨w, hw, rfl⟩
  rw [circRadius_image_isometry, circRadius_image_isometry]; exact hx w hw

/-! ### Part 2: Asymptotic (tail) radius function `limsup_n dist x (J n)` -/

/-- The asymptotic (tail) circumradius of a sequence `J : ℕ → X` measured from `x`:
`limsup_{n → ∞} dist x (J n)`, computed via `ℝ≥0∞` so `limsup` is unconditionally measurable. -/
noncomputable def tailRadius {X : Type*} [MetricSpace X] (J : ℕ → X) (x : X) : ℝ :=
  (Filter.limsup (fun n => ENNReal.ofReal (dist x (J n))) atTop).toReal

lemma tailRadius_nonneg {X : Type*} [MetricSpace X] (J : ℕ → X) (x : X) :
    0 ≤ tailRadius J x := ENNReal.toReal_nonneg

/-- Shifting a sequence to its tail leaves `tailRadius` unchanged. -/
theorem tailRadius_shift {X : Type*} [MetricSpace X] (J : ℕ → X) (x : X) :
    tailRadius (fun n => J (n + 1)) x = tailRadius J x := by
  unfold tailRadius; congr 1
  exact Filter.limsup_nat_add (fun n => ENNReal.ofReal (dist x (J n))) 1

lemma tailRadius_isometry {Y X : Type*} [MetricSpace Y] [MetricSpace X]
    (φ : Y ≃ᵢ X) (J : ℕ → Y) (x : Y) :
    tailRadius (fun n => φ (J n)) (φ x) = tailRadius J x := by
  simp [tailRadius, φ.dist_eq]

private lemma limsup_ofReal_dist_ne_top {X : Type*} [MetricSpace X] {J : ℕ → X}
    (hJ : Bornology.IsBounded (range J)) (x : X) :
    Filter.limsup (fun n => ENNReal.ofReal (dist x (J n))) atTop ≠ ⊤ := by
  rcases hJ.subset_closedBall x with ⟨r, hr⟩
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
    Filter.limsup_le_of_le (by isBoundedDefault) <| Eventually.of_forall fun n =>
      ENNReal.ofReal_le_ofReal (by rw [dist_comm]; exact hr (mem_range_self n))

private lemma tailRadius_le_of_eventually_le {X : Type*} [MetricSpace X] {J : ℕ → X}
    {x : X} {R : ℝ} (hR : 0 ≤ R) (h : ∀ᶠ n in atTop, dist x (J n) ≤ R) :
    tailRadius J x ≤ R := by
  have hlim : Filter.limsup (fun n => ENNReal.ofReal (dist x (J n))) atTop ≤ ENNReal.ofReal R :=
    Filter.limsup_le_of_le (by isBoundedDefault) (h.mono fun _ hn => ENNReal.ofReal_le_ofReal hn)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim).trans_eq (ENNReal.toReal_ofReal hR)

private lemma eventually_dist_lt_tailRadius_add {X : Type*} [MetricSpace X] {J : ℕ → X}
    (hJ : Bornology.IsBounded (range J)) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, dist x (J n) < tailRadius J x + ε := by
  have hpos : 0 < tailRadius J x + ε := by linarith [tailRadius_nonneg J x]
  have hlt : Filter.limsup (fun n => ENNReal.ofReal (dist x (J n))) atTop <
      ENNReal.ofReal (tailRadius J x + ε) := by
    rw [← ENNReal.ofReal_toReal (limsup_ofReal_dist_ne_top hJ x)]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (show tailRadius J x < tailRadius J x + ε by
      linarith)
  filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with n hn
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hn

/-- For a bounded sequence `J : ℕ → X`, `tailRadius J` is `1`-Lipschitz. -/
theorem lipschitzWith_tailRadius {X : Type*} [MetricSpace X] {J : ℕ → X}
    (hJ : Bornology.IsBounded (range J)) : LipschitzWith 1 (tailRadius J) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  have hstep : ∀ a b : X, tailRadius J a - tailRadius J b ≤ dist a b := fun a b => by
    have hle : tailRadius J a ≤ dist a b + tailRadius J b :=
      le_of_forall_pos_le_add fun ε hε =>
        tailRadius_le_of_eventually_le
          (by linarith [dist_nonneg (x := a) (y := b), tailRadius_nonneg J b])
          ((eventually_dist_lt_tailRadius_add hJ b hε).mono fun n hn => by
            linarith [dist_triangle a b (J n)])
    linarith
  exact ⟨hstep x y, by rw [dist_comm]; exact hstep y x⟩

/-- For each fixed `x : X`, `ω ↦ tailRadius (fun n => J n ω) x` is measurable whenever each
`J n : Ω → X` is measurable. -/
theorem measurable_tailRadius {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {J : ℕ → Ω → X} (hJ : ∀ n, Measurable (J n)) (x : X) :
    Measurable (fun ω => tailRadius (fun n => J n ω) x) := by
  have hstep : ∀ n, Measurable (fun ω => ENNReal.ofReal (dist x (J n ω))) := fun n =>
    ENNReal.measurable_ofReal.comp ((continuous_const.dist continuous_id).measurable.comp (hJ n))
  have hlim : Measurable (fun ω =>
      Filter.limsup (fun n => ENNReal.ofReal (dist x (J n ω))) atTop) := by
    have heq : (fun ω => Filter.limsup (fun n => ENNReal.ofReal (dist x (J n ω))) atTop) =
        fun ω => ⨅ N : ℕ, ⨆ n : ℕ, ⨆ (_ : N ≤ n), ENNReal.ofReal (dist x (J n ω)) := by
      ext ω; exact Filter.limsup_eq_iInf_iSup_of_nat
    rw [heq]
    refine Measurable.iInf fun N => Measurable.iSup fun n => ?_
    by_cases hNn : N ≤ n
    · simp only [ciSup_pos hNn]; exact hstep n
    · simp only [iSup_neg hNn]; exact measurable_const
  exact ENNReal.measurable_toReal.comp hlim

/-- Strict midpoint squared-distance inequality passes through `limsup` to `tailRadius`. -/
lemma tailRadius_sq_midpoint_le {X : Type*} [MetricSpace X] {B : Set X} {J : ℕ → X}
    (hJB : ∀ n, J n ∈ B) (hJ : Bornology.IsBounded (range J)) {c : ℝ} {x y m : X}
    (hmid : ∀ w ∈ B, dist m w ^ 2 ≤ (dist x w ^ 2 + dist y w ^ 2) / 2 - c * dist x y ^ 2) :
    tailRadius J m ^ 2 ≤ (tailRadius J x ^ 2 + tailRadius J y ^ 2) / 2 - c * dist x y ^ 2 := by
  have heps : ∀ ε : ℝ, 0 < ε → tailRadius J m ^ 2 ≤
      ((tailRadius J x + ε) ^ 2 + (tailRadius J y + ε) ^ 2) / 2 - c * dist x y ^ 2 := by
    intro ε hε
    set M := ((tailRadius J x + ε) ^ 2 + (tailRadius J y + ε) ^ 2) / 2 - c * dist x y ^ 2
    have hpt : ∀ᶠ n in atTop, dist m (J n) ^ 2 ≤ M := by
      filter_upwards [eventually_dist_lt_tailRadius_add hJ x hε,
        eventually_dist_lt_tailRadius_add hJ y hε] with n hnx hny
      have h1 := hmid (J n) (hJB n)
      have h2 : dist x (J n) ^ 2 ≤ (tailRadius J x + ε) ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := x) (y := J n), tailRadius_nonneg J x]) hnx.le
      have h3 : dist y (J n) ^ 2 ≤ (tailRadius J y + ε) ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := y) (y := J n), tailRadius_nonneg J y]) hny.le
      dsimp only [M]; linarith
    have hM : 0 ≤ M := let ⟨_, hn⟩ := hpt.exists; le_trans (sq_nonneg _) hn
    have hle : tailRadius J m ≤ Real.sqrt M :=
      tailRadius_le_of_eventually_le (Real.sqrt_nonneg M)
        (hpt.mono fun _ hn => Real.le_sqrt_of_sq_le hn)
    have hsq : tailRadius J m ^ 2 ≤ Real.sqrt M ^ 2 :=
      sq_le_sq' (by linarith [tailRadius_nonneg J m, Real.sqrt_nonneg M]) hle
    rwa [Real.sq_sqrt hM] at hsq
  have htend : Tendsto
      (fun ε : ℝ => ((tailRadius J x + ε) ^ 2 + (tailRadius J y + ε) ^ 2) / 2 - c * dist x y ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (((tailRadius J x + 0) ^ 2 + (tailRadius J y + 0) ^ 2) / 2 - c * dist x y ^ 2)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  simpa using ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε => heps ε hε)

/-- **Tail circumcenter uniqueness**: under `StrictMidpointSqConvex B`, a bounded sequence
`J : ℕ → X` in `B` has at most one minimizer of `tailRadius J` in `B`. -/
theorem tailCircumcenter_unique {X : Type*} [MetricSpace X] {B : Set X} {J : ℕ → X}
    (hcat0 : StrictMidpointSqConvex B) (hJB : ∀ n, J n ∈ B) (hJ : Bornology.IsBounded (range J))
    {x y : X} (hxB : x ∈ B) (hyB : y ∈ B)
    (hx : ∀ z ∈ B, tailRadius J x ≤ tailRadius J z)
    (hy : ∀ z ∈ B, tailRadius J y ≤ tailRadius J z) : x = y := by
  rcases hcat0 with ⟨c, hc, hmid⟩
  rcases hmid x hxB y hyB with ⟨m, hmB, hm⟩
  have hxy : tailRadius J x = tailRadius J y := le_antisymm (hx y hyB) (hy x hxB)
  have hxm_sq : tailRadius J x ^ 2 ≤ tailRadius J m ^ 2 :=
    sq_le_sq' (by linarith [tailRadius_nonneg J x, tailRadius_nonneg J m]) (hx m hmB)
  have hmid_sq := tailRadius_sq_midpoint_le hJB hJ hm
  rw [← hxy] at hmid_sq
  have hdist_sq : dist x y ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hc
  exact dist_eq_zero.mp (by nlinarith [sq_nonneg (dist x y)])

/-- **Tail circumcenter existence and uniqueness** on a nonempty compact domain `B` with
`StrictMidpointSqConvex B`. -/
theorem tailCircumcenter_exists_unique {X : Type*} [MetricSpace X] {B : Set X} {J : ℕ → X}
    (hB : IsCompact B) (hBne : B.Nonempty) (hcat0 : StrictMidpointSqConvex B)
    (hJB : ∀ n, J n ∈ B) :
    ∃! x, x ∈ B ∧ ∀ z ∈ B, tailRadius J x ≤ tailRadius J z := by
  have hJ : Bornology.IsBounded (range J) := hB.isBounded.subset (range_subset_iff.mpr hJB)
  rcases hB.exists_isMinOn hBne (lipschitzWith_tailRadius hJ).continuous.continuousOn with
    ⟨x, hxB, hxmin⟩
  exact ⟨x, ⟨hxB, fun z hz => hxmin hz⟩, fun y ⟨hyB, hymin⟩ =>
    tailCircumcenter_unique hcat0 hJB hJ hyB hxB hymin (fun z hz => hxmin hz)⟩

/-- **Fiber isometry & tail-shift equivariance**: if an isometry `φ : Y ≃ᵢ X` sends `B'` onto `B`
and maps `J'` to the tail `n ↦ J (n + 1)`, then `φ` maps the tail circumcenter of `J'` to the
unique tail circumcenter of `J`. -/
theorem tailCircumcenter_isometry_equivariant {Y X : Type*} [MetricSpace Y] [MetricSpace X]
    {B' : Set Y} {B : Set X} {J' : ℕ → Y} {J : ℕ → X}
    (φ : Y ≃ᵢ X) (hφB : φ '' B' = B) (hφJ : ∀ n, φ (J' n) = J (n + 1))
    (hcat0 : StrictMidpointSqConvex B) (hJB : ∀ n, J n ∈ B)
    (hJ : Bornology.IsBounded (range J)) {x : Y} {y : X}
    (hxB : x ∈ B') (hx : ∀ z ∈ B', tailRadius J' x ≤ tailRadius J' z)
    (hyB : y ∈ B) (hy : ∀ z ∈ B, tailRadius J y ≤ tailRadius J z) : y = φ x := by
  have hrad : ∀ w : Y, tailRadius J (φ w) = tailRadius J' w := fun w => by
    rw [← tailRadius_shift J (φ w), ← tailRadius_isometry φ J' w]
    congr 1; funext n; exact (hφJ n).symm
  have hφxB : φ x ∈ B := by rw [← hφB]; exact mem_image_of_mem φ hxB
  refine tailCircumcenter_unique hcat0 hJB hJ hyB hφxB hy fun z hz => ?_
  rw [← hφB] at hz; rcases hz with ⟨w, hw, rfl⟩
  rw [hrad x, hrad w]; exact hx w hw

/-! ### Part 3: Measurable first-index selection from a countable dense subset -/

private lemma iInf_dense_eq_min {B : Type*} [MetricSpace B] {q : ℕ → B} (hq : DenseRange q)
    {f : B → ℝ} (hf : Continuous f) {x : B} (hmin : ∀ y, f x ≤ f y) : (⨅ j, f (q j)) = f x := by
  have hbdd : BddBelow (range (fun j => f (q j))) := ⟨f x, by rintro _ ⟨j, rfl⟩; exact hmin (q j)⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_ciInf fun j => hmin (q j))
  rcases hq.exists_mem_open ((isOpen_Iio (a := f x + ε)).preimage hf) ⟨x, by simp [hε]⟩ with
    ⟨j, hj⟩
  exact le_trans (ciInf_le hbdd j) (le_of_lt hj)

private lemma exists_approx_index {Ω B : Type*} [MetricSpace B] {q : ℕ → B} (hq : DenseRange q)
    {r : Ω → B → ℝ} (hr_cont : ∀ ω, Continuous (r ω)) {x_star : Ω → B}
    (hx_min : ∀ ω y, r ω (x_star ω) ≤ r ω y) (m : ℕ) (ω : Ω) :
    ∃ k : ℕ, r ω (q k) < (⨅ j, r ω (q j)) + 1 / ((m : ℝ) + 1) := by
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hinf := iInf_dense_eq_min hq (hr_cont ω) (hx_min ω)
  exact hq.exists_mem_open (isOpen_Iio.preimage (hr_cont ω))
    ⟨x_star ω, by rw [mem_preimage, mem_Iio, hinf]; linarith⟩

/-- First index `k` in `q` whose radius `r ω (q k)` is within `1 / (m + 1)` of `⨅ j, r ω (q j)`. -/
noncomputable def firstApproxIndex {Ω B : Type*} [MetricSpace B] {q : ℕ → B} (hq : DenseRange q)
    {r : Ω → B → ℝ} (hr_cont : ∀ ω, Continuous (r ω)) {x_star : Ω → B}
    (hx_min : ∀ ω y, r ω (x_star ω) ≤ r ω y) (m : ℕ) (ω : Ω) : ℕ :=
  open Classical in Nat.find (exists_approx_index hq hr_cont hx_min m ω)

/-- First-index `1 / (m + 1)`-approximate minimizer picked from the enumerated dense subset `q`. -/
noncomputable def approxMin {Ω B : Type*} [MetricSpace B] {q : ℕ → B} (hq : DenseRange q)
    {r : Ω → B → ℝ} (hr_cont : ∀ ω, Continuous (r ω)) {x_star : Ω → B}
    (hx_min : ∀ ω y, r ω (x_star ω) ≤ r ω y) (m : ℕ) (ω : Ω) : B :=
  q (firstApproxIndex hq hr_cont hx_min m ω)

/-- Each `1 / (m + 1)`-approximate first-index choice is measurable. -/
theorem measurable_approxMin {Ω B : Type*} [MeasurableSpace Ω] [MetricSpace B] [MeasurableSpace B]
    {q : ℕ → B} (hq : DenseRange q) {r : Ω → B → ℝ}
    (hr_meas : ∀ k, Measurable (fun ω => r ω (q k))) (hr_cont : ∀ ω, Continuous (r ω))
    {x_star : Ω → B} (hx_min : ∀ ω y, r ω (x_star ω) ≤ r ω y) (m : ℕ) :
    Measurable (approxMin hq hr_cont hx_min m) := by
  have hinf_meas : Measurable (fun ω => ⨅ j, r ω (q j)) := by
    refine measurable_of_Iio fun a => ?_
    have heq : (fun ω => ⨅ j, r ω (q j)) ⁻¹' Iio a = ⋃ j, (fun ω => r ω (q j)) ⁻¹' Iio a := by
      ext ω
      have hbdd : BddBelow (range (fun j => r ω (q j))) :=
        ⟨r ω (x_star ω), by rintro _ ⟨j, rfl⟩; exact hx_min ω (q j)⟩
      simp only [mem_preimage, mem_Iio, mem_iUnion, ciInf_lt_iff hbdd]
    rw [heq]
    exact MeasurableSet.iUnion fun j => measurableSet_Iio.preimage (hr_meas j)
  have hP_meas : ∀ j, MeasurableSet
      {ω | r ω (q j) < (⨅ i, r ω (q i)) + 1 / ((m : ℝ) + 1)} := fun j =>
    measurableSet_lt (hr_meas j) (hinf_meas.add measurable_const)
  have hidx_meas : Measurable (firstApproxIndex hq hr_cont hx_min m) := by
    refine measurable_to_countable' fun k => ?_
    have heq : firstApproxIndex hq hr_cont hx_min m ⁻¹' {k} =
        {ω | r ω (q k) < (⨅ i, r ω (q i)) + 1 / ((m : ℝ) + 1)} ∩
          ⋂ j ∈ Finset.range k, {ω | r ω (q j) < (⨅ i, r ω (q i)) + 1 / ((m : ℝ) + 1)}ᶜ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, firstApproxIndex, Nat.find_eq_iff,
        mem_inter_iff, mem_ofPred_eq, mem_iInter, Finset.mem_range, mem_compl_iff]
    rw [heq]
    exact (hP_meas k).inter (Finset.measurableSet_biInter (Finset.range k) fun j _ =>
      (hP_meas j).compl)
  exact measurable_from_top.comp hidx_meas

/-- By compactness of `B` and uniqueness of `x_star ω`, `approxMin m ω → x_star ω`. -/
theorem tendsto_approxMin {Ω B : Type*} [MetricSpace B] [CompactSpace B]
    {q : ℕ → B} (hq : DenseRange q) {r : Ω → B → ℝ}
    (hr_cont : ∀ ω, Continuous (r ω)) {x_star : Ω → B}
    (hx_min : ∀ ω y, r ω (x_star ω) ≤ r ω y)
    (hx_uniq : ∀ ω y, r ω y = r ω (x_star ω) → y = x_star ω) (ω : Ω) :
    Tendsto (fun m => approxMin hq hr_cont hx_min m ω) atTop (𝓝 (x_star ω)) := by
  have hval : Tendsto (fun m => r ω (approxMin hq hr_cont hx_min m ω)) atTop
      (𝓝 (r ω (x_star ω))) := by
    have hupper : Tendsto (fun m : ℕ => r ω (x_star ω) + 1 / ((m : ℝ) + 1)) atTop
        (𝓝 (r ω (x_star ω) + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun m => hx_min ω _) fun m => ?_
    have hspec : r ω (approxMin hq hr_cont hx_min m ω) <
        (⨅ j, r ω (q j)) + 1 / ((m : ℝ) + 1) :=
      open Classical in Nat.find_spec (exists_approx_index hq hr_cont hx_min m ω)
    rw [iInf_dense_eq_min hq (hr_cont ω) (hx_min ω)] at hspec
    exact hspec.le
  refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun _ => mem_univ _) fun y _ hy => ?_
  have hcl : ClusterPt (r ω y) (𝓝 (r ω (x_star ω))) :=
    ClusterPt.map hy (hr_cont ω).continuousAt (Filter.tendsto_map'_iff.mpr hval)
  exact hx_uniq ω y (eq_of_nhds_neBot hcl)

/-- **Measurable unique minimizer**: if `x_star ω` is the unique global minimizer on a compact
metric space `B` of a function `r ω` that is continuous on `B` and measurable at each point of a
dense sequence `q`, then `x_star` is measurable. -/
theorem measurable_unique_minimizer {Ω B : Type*} [MeasurableSpace Ω] [MetricSpace B]
    [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    {q : ℕ → B} (hq : DenseRange q) {r : Ω → B → ℝ}
    (hr_meas : ∀ k, Measurable (fun ω => r ω (q k))) (hr_cont : ∀ ω, Continuous (r ω))
    {x_star : Ω → B} (hx_min : ∀ ω y, r ω (x_star ω) ≤ r ω y)
    (hx_uniq : ∀ ω y, r ω y = r ω (x_star ω) → y = x_star ω) : Measurable x_star :=
  measurable_of_tendsto_metrizable
    (fun m => measurable_approxMin hq hr_meas hr_cont hx_min m)
    (tendsto_pi_nhds.mpr fun ω => tendsto_approxMin hq hr_cont hx_min hx_uniq ω)

/-- **Measurability of the unique tail circumcenter** (Theorem 12.1, Part 2):
if `B` is a nonempty compact domain in `X` satisfying `StrictMidpointSqConvex B` and
`J : ℕ → Ω → X` is a sequence of measurable maps into `B`, then the unique tail circumcenter map
`x_star : Ω → B` is measurable. -/
theorem measurable_tailCircumcenter {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {B : Set X}
    (hB : IsCompact B) (hBne : B.Nonempty) (hcat0 : StrictMidpointSqConvex B)
    {J : ℕ → Ω → X} (hJ_meas : ∀ n, Measurable (J n)) (hJB : ∀ n ω, J n ω ∈ B)
    {x_star : Ω → B}
    (hx_min : ∀ ω (z : B), tailRadius (fun n => J n ω) (x_star ω) ≤
      tailRadius (fun n => J n ω) z) : Measurable x_star := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have : Nonempty B := hBne.to_subtype
  rcases TopologicalSpace.exists_dense_seq B with ⟨q, hq⟩
  refine measurable_unique_minimizer hq
    (r := fun ω (x : B) => tailRadius (fun n => J n ω) x.1)
    (fun k => measurable_tailRadius hJ_meas (q k).1)
    (fun ω => (lipschitzWith_tailRadius
      (hB.isBounded.subset (range_subset_iff.mpr fun n => hJB n ω))).continuous.comp
      continuous_subtype_val)
    hx_min fun ω y hy => Subtype.ext ?_
  have hJω : Bornology.IsBounded (range fun n => J n ω) :=
    hB.isBounded.subset (range_subset_iff.mpr fun n => hJB n ω)
  exact tailCircumcenter_unique hcat0 (fun n => hJB n ω) hJω y.2 (x_star ω).2
    (fun z hz => by rw [hy]; exact hx_min ω ⟨z, hz⟩) (fun z hz => hx_min ω ⟨z, hz⟩)

end Thurston.Core
