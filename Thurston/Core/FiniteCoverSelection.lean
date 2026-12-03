import Mathlib

/-!
# Lemma 6.1 (`l:finitecover`): Finite covering over a fixed subsurface — selection & monodromy

Formalization of the four algebraic, measure-theoretic, and group-action engines in the proof of
Lemma 6.1 (`l:finitecover`) from S. van Strien,
*The Thurston algorithm for meromorphic and rational maps* (version 22, 3 December 2026).

Here we prove:
1. **Bounded-fiber sheet selection** (`exists_sheet_density_gt_of_bounded_fiber`):
   over a positive-measure set `U` where total mass exceeds `3m/4`, tail mass is less than `m/4`,
   and at most `M` good sheets lie in each fiber, some sheet density exceeds `m / (2 M μ(U))`.
2. **Complex alignment / triangle-inequality defect** (`fiber_alignment_defect_sum`,
   `fiber_alignment_defect_le`, and the countable `tsum` versions
   `fiber_alignment_defect_tsum`, `fiber_alignment_defect_le_tsum`):
   on each fiber with `p = ∑ b`, the nonnegative defects `(|b / p| - Re(b / p)) * |p|` sum to
   `(∑ |b|) - |p|`, bounding any single chosen branch by `(∑ |b|) - |p|`.
3. **Word-length orbit growth** (`reach_stabilizes_at_orbit`, `orbit_eq_reach_or_card_ge`,
   `reach_card_ge_succ_of_orbit_gt`):
   under a finite generating set `S`, the `k`-step reachable set grows strictly at every step until
   it stabilizes at the full orbit of `⟨S⟩`.
4. **Mass-exhaustion degree bound** (`orbit_eq_reach_and_card_le_of_mass_bound`,
   `orbit_finite_and_card_le_of_mass_bound`):
   if disjoint sheets reached in `≤ J` steps each carry mass `≥ δ` inside total mass `≤ 1`
   with `(J + 1) δ > 1`, then the orbit is finite of cardinality at most `J`.
5. **Proper subgroup from infinite transitive monodromy**
   (`subgroup_ne_top_of_finite_orbit_of_infinite_transitive`):
   a subgroup with a finite orbit inside an infinite transitive `G`-set is a proper subgroup of `G`.
-/

open MeasureTheory Finset

namespace Thurston.Core

/-! ### 1. Bounded-fiber sheet selection -/

/-- Integral pigeonhole over bounded fibers: if the good-sheet contribution `goodMass` integrates
to more than `m / 2` over a measurable set `U` of positive finite measure, and at each `w ∈ U`
we have `goodMass w ≤ ∑ i ∈ S w, dens i w` with `(S w).card ≤ M`, then some sheet attains
density strictly greater than `m / (2 * M * μ.real U)`. -/
theorem exists_sheet_density_gt_of_good_mass {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (U : Set α) (m : ℝ) (M : ℕ)
    (goodMass : α → ℝ) (S : α → Finset ι) (dens : ι → α → ℝ)
    (hm : 0 ≤ m) (hM : 1 ≤ M) (hU_meas : MeasurableSet U) (hU : 0 < μ.real U)
    (hgood_int : IntegrableOn goodMass U μ)
    (hgood_gt : m / 2 < ∫ w in U, goodMass w ∂μ)
    (hfiber : ∀ w ∈ U, goodMass w ≤ ∑ i ∈ S w, dens i w)
    (hcard : ∀ w ∈ U, (S w).card ≤ M) :
    ∃ w ∈ U, ∃ i ∈ S w, m / (2 * (M : ℝ) * μ.real U) < dens i w := by
  by_contra hno
  push Not at hno
  set c : ℝ := m / (2 * (M : ℝ) * μ.real U)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hc_nonneg : 0 ≤ c := div_nonneg hm (by positivity)
  have hpt : ∀ w ∈ U, goodMass w ≤ (M : ℝ) * c := by
    intro w hw
    calc goodMass w
        ≤ ∑ i ∈ S w, dens i w := hfiber w hw
      _ ≤ ∑ _i ∈ S w, c := Finset.sum_le_sum (fun i hi => hno w hw i hi)
      _ = ((S w).card : ℝ) * c := by simp
      _ ≤ (M : ℝ) * c := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard w hw) hc_nonneg
  have hU_fin : μ U ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hU).2.ne
  have hconst_int : IntegrableOn (fun _ : α => (M : ℝ) * c) U μ :=
    integrableOn_const (hs := hU_fin)
  have hint := setIntegral_mono_on hgood_int hconst_int hU_meas hpt
  rw [setIntegral_const, smul_eq_mul] at hint
  have hval : μ.real U * ((M : ℝ) * c) = m / 2 := by
    dsimp only [c]
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    have hU_ne : μ.real U ≠ 0 := hU.ne'
    field_simp
  linarith

/-- **Lemma 6.1 (sheet selection)**: if the total mass over `U` exceeds `3m/4`, the tail mass
outside the bounded-fiber set `K_n` is less than `m/4`, and at most `M` good sheets lie in each
fiber over `U`, then some good sheet has density strictly greater than `m / (2 * M * μ.real U)`. -/
theorem exists_sheet_density_gt_of_bounded_fiber {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (U : Set α) (m : ℝ) (M : ℕ)
    (totalMass goodMass tailMass : α → ℝ) (S : α → Finset ι) (dens : ι → α → ℝ)
    (hm : 0 ≤ m) (hM : 1 ≤ M) (hU_meas : MeasurableSet U) (hU : 0 < μ.real U)
    (htotal_int : IntegrableOn totalMass U μ)
    (hgood_int : IntegrableOn goodMass U μ)
    (htail_int : IntegrableOn tailMass U μ)
    (hsplit : ∀ w ∈ U, totalMass w ≤ goodMass w + tailMass w)
    (htotal_gt : 3 * m / 4 < ∫ w in U, totalMass w ∂μ)
    (htail_lt : ∫ w in U, tailMass w ∂μ < m / 4)
    (hfiber : ∀ w ∈ U, goodMass w ≤ ∑ i ∈ S w, dens i w)
    (hcard : ∀ w ∈ U, (S w).card ≤ M) :
    ∃ w ∈ U, ∃ i ∈ S w, m / (2 * (M : ℝ) * μ.real U) < dens i w := by
  have hle : ∫ w in U, totalMass w ∂μ ≤
      (∫ w in U, goodMass w ∂μ) + ∫ w in U, tailMass w ∂μ := by
    calc ∫ w in U, totalMass w ∂μ
        ≤ ∫ w in U, (goodMass w + tailMass w) ∂μ :=
          setIntegral_mono_on htotal_int (hgood_int.add htail_int) hU_meas hsplit
      _ = (∫ w in U, goodMass w ∂μ) + ∫ w in U, tailMass w ∂μ :=
          integral_add hgood_int htail_int
  have hgood_gt : m / 2 < ∫ w in U, goodMass w ∂μ := by linarith
  exact exists_sheet_density_gt_of_good_mass μ U m M goodMass S dens
    hm hM hU_meas hU hgood_int hgood_gt hfiber hcard

/-! ### 2. Complex alignment / triangle-inequality defect -/

/-- Each individual complex alignment defect `(|b / p| - Re(b / p)) * |p|` is nonnegative. -/
lemma alignment_defect_nonneg (b p : ℂ) :
    0 ≤ (‖b / p‖ - (b / p).re) * ‖p‖ :=
  mul_nonneg (sub_nonneg.mpr (Complex.re_le_norm (b / p))) (norm_nonneg p)

/-- On a finite fiber `s` with nonzero sum `p = ∑ i ∈ s, b i`, the alignment defects sum exactly
to `(∑ i ∈ s, ‖b i‖) - ‖p‖`. -/
theorem fiber_alignment_defect_sum {ι : Type*} (s : Finset ι) (b : ι → ℂ)
    (hp : ∑ i ∈ s, b i ≠ 0) :
    let p := ∑ i ∈ s, b i
    ∑ i ∈ s, (‖b i / p‖ - (b i / p).re) * ‖p‖ = (∑ i ∈ s, ‖b i‖) - ‖p‖ := by
  intro p
  have hp_norm : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hterm : ∀ i,
      (‖b i / p‖ - (b i / p).re) * ‖p‖ = ‖b i‖ - (b i / p).re * ‖p‖ := by
    intro i
    rw [sub_mul, norm_div, div_mul_cancel₀ _ hp_norm]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hre : ∑ i ∈ s, (b i / p).re = 1 := by
    rw [← Complex.re_sum, ← Finset.sum_div, div_self hp, Complex.one_re]
  rw [hre, one_mul]

/-- **Lemma 6.1 (alignment defect, finite fiber)**: for any chosen branch `i₀ ∈ s` on a fiber
with nonzero sum `p = ∑ i ∈ s, b i`, its nonnegative alignment defect is bounded by the total
triangle-inequality defect `(∑ i ∈ s, ‖b i‖) - ‖p‖`. -/
theorem fiber_alignment_defect_le {ι : Type*} (s : Finset ι) (b : ι → ℂ)
    (hp : ∑ i ∈ s, b i ≠ 0) {i₀ : ι} (hi₀ : i₀ ∈ s) :
    let p := ∑ i ∈ s, b i
    0 ≤ (‖b i₀ / p‖ - (b i₀ / p).re) * ‖p‖ ∧
      (‖b i₀ / p‖ - (b i₀ / p).re) * ‖p‖ ≤ (∑ i ∈ s, ‖b i‖) - ‖p‖ := by
  intro p
  refine ⟨alignment_defect_nonneg (b i₀) p, ?_⟩
  rw [← fiber_alignment_defect_sum s b hp]
  exact Finset.single_le_sum (f := fun i => (‖b i / p‖ - (b i / p).re) * ‖p‖)
    (fun i _ => alignment_defect_nonneg (b i) p) hi₀

/-- On a summable (possibly infinite) fiber with nonzero sum `p = ∑' i, b i`, the alignment
defects are summable and sum to `(∑' i, ‖b i‖) - ‖p‖`. -/
theorem fiber_alignment_defect_tsum {ι : Type*} (b : ι → ℂ)
    (hb : Summable fun i => ‖b i‖) (hp : ∑' i, b i ≠ 0) :
    let p := ∑' i, b i
    Summable (fun i => (‖b i / p‖ - (b i / p).re) * ‖p‖) ∧
      ∑' i, (‖b i / p‖ - (b i / p).re) * ‖p‖ = (∑' i, ‖b i‖) - ‖p‖ := by
  intro p
  have hp_norm : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hterm : (fun i => (‖b i / p‖ - (b i / p).re) * ‖p‖) =
      fun i => ‖b i‖ - (b i / p).re * ‖p‖ := by
    ext i
    rw [sub_mul, norm_div, div_mul_cancel₀ _ hp_norm]
  have hb_div : Summable (fun i => b i / p) := hb.of_norm.div_const p
  have hre_sum : Summable (fun i => (b i / p).re) :=
    Complex.reCLM.summable hb_div
  have hre_mul_sum : Summable (fun i => (b i / p).re * ‖p‖) :=
    hre_sum.mul_right ‖p‖
  rw [hterm]
  refine ⟨hb.sub hre_mul_sum, ?_⟩
  rw [hb.tsum_sub hre_mul_sum, tsum_mul_right]
  have hre : ∑' i, (b i / p).re = 1 := by
    have h1 := (Complex.reCLM.map_tsum hb_div).symm
    change ∑' i, (b i / p).re = (∑' i, b i / p).re at h1
    rw [h1, tsum_div_const, div_self hp, Complex.one_re]
  rw [hre, one_mul]

/-- **Lemma 6.1 (alignment defect, countable/infinite fiber)**: for any branch `i₀` in an
absolutely summable fiber with nonzero sum `p = ∑' i, b i`, its alignment defect lies in
`[0, (∑' i, ‖b i‖) - ‖p‖]`. -/
theorem fiber_alignment_defect_le_tsum {ι : Type*} (b : ι → ℂ)
    (hb : Summable fun i => ‖b i‖) (hp : ∑' i, b i ≠ 0) (i₀ : ι) :
    let p := ∑' i, b i
    0 ≤ (‖b i₀ / p‖ - (b i₀ / p).re) * ‖p‖ ∧
      (‖b i₀ / p‖ - (b i₀ / p).re) * ‖p‖ ≤ (∑' i, ‖b i‖) - ‖p‖ := by
  intro p
  obtain ⟨hsum, heq⟩ := fiber_alignment_defect_tsum b hb hp
  refine ⟨alignment_defect_nonneg (b i₀) p, ?_⟩
  rw [← heq]
  exact hsum.le_tsum i₀ (fun i _ => alignment_defect_nonneg (b i) p)

/-! ### 3. Word-length orbit growth -/

section OrbitGrowth

variable {G X : Type*} [Group G] [MulAction G X]

/-- One step of expanding a finite set of sheets `A` by a finite set of group elements `S`. -/
def reachStep [DecidableEq X] (S : Finset G) (A : Finset X) : Finset X :=
  A ∪ S.biUnion (fun g => A.image (fun x => g • x))

/-- The finite set of sheets reachable from `x₀` by words in `S` of length at most `k`. -/
def reach [DecidableEq X] (S : Finset G) : ℕ → X → Finset X
  | 0, x₀ => {x₀}
  | k + 1, x₀ => reachStep S (reach S k x₀)

lemma reach_subset_succ [DecidableEq X] (S : Finset G) (k : ℕ) (x₀ : X) :
    reach S k x₀ ⊆ reach S (k + 1) x₀ :=
  Finset.subset_union_left

lemma mem_reach_self [DecidableEq X] (S : Finset G) (k : ℕ) (x₀ : X) :
    x₀ ∈ reach S k x₀ := by
  induction k with
  | zero => simp [reach]
  | succ k ih => exact reach_subset_succ S k x₀ ih

lemma smul_mem_reach_succ [DecidableEq X] (S : Finset G) (k : ℕ) (x₀ : X)
    {g : G} (hg : g ∈ S) {x : X} (hx : x ∈ reach S k x₀) :
    g • x ∈ reach S (k + 1) x₀ := by
  refine Finset.mem_union_right _ ?_
  exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

/-- Every sheet reached by words in `S` of length `≤ k` lies in the `⟨S⟩`-orbit of `x₀`. -/
lemma reach_subset_orbit [DecidableEq X] (S : Finset G) (k : ℕ) (x₀ : X) :
    (reach S k x₀ : Set X) ⊆ MulAction.orbit (Subgroup.closure (S : Set G)) x₀ := by
  induction k with
  | zero =>
    intro y hy
    simp only [reach, Finset.coe_singleton, Set.mem_singleton_iff] at hy
    rw [hy]
    exact MulAction.mem_orbit_self x₀
  | succ k ih =>
    intro y hy
    simp only [reach, reachStep, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_image] at hy
    rcases hy with hy | ⟨g, hg, x, hx, rfl⟩
    · exact ih hy
    · obtain ⟨h, rfl⟩ := ih hx
      refine ⟨⟨g, Subgroup.subset_closure hg⟩ * h, ?_⟩
      change (g * (h : G)) • x₀ = g • ((h : G) • x₀)
      exact mul_smul g (h : G) x₀

/-- If `reach S (k + 1) x₀ = reach S k x₀`, then `reach S k x₀` is already the entire orbit of
`x₀` under `Subgroup.closure S`. (Since `reach S k x₀` is finite, closure under every `g ∈ S`
automatically implies closure under `g⁻¹` as well.) -/
theorem reach_stabilizes_at_orbit [DecidableEq X] (S : Finset G) (k : ℕ) (x₀ : X)
    (hstab : reach S (k + 1) x₀ = reach S k x₀) :
    (reach S k x₀ : Set X) = MulAction.orbit (Subgroup.closure (S : Set G)) x₀ := by
  apply Set.Subset.antisymm (reach_subset_orbit S k x₀)
  have hclosed : ∀ h ∈ Subgroup.closure (S : Set G),
      ∀ x ∈ reach S k x₀, h • x ∈ reach S k x₀ := by
    intro h hh
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
    · intro g hg x hx
      rw [← hstab]
      exact smul_mem_reach_succ S k x₀ hg hx
    · intro x hx
      simpa using hx
    · intro a b _ _ ha hb x hx
      rw [mul_smul]
      exact ha _ (hb _ hx)
    · intro a _ ha x hx
      set A := reach S k x₀
      have himg_sub : A.image (fun y => a • y) ⊆ A := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        exact ha y hy
      have himg_card : (A.image (fun y => a • y)).card = A.card :=
        Finset.card_image_of_injective A (MulAction.injective a)
      have himg_eq : A.image (fun y => a • y) = A :=
        Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
      have hx' : x ∈ A.image (fun y => a • y) := himg_eq.symm ▸ hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx'
      simpa [← hxy] using hy
  rintro y ⟨⟨h, hh⟩, rfl⟩
  exact hclosed h hh x₀ (mem_reach_self S k x₀)

/-- Dichotomy of word-length growth: after `k` steps, either `reach S k x₀` has already exhausted
the entire `⟨S⟩`-orbit, or it contains at least `k + 1` distinct sheets. -/
theorem orbit_eq_reach_or_card_ge [DecidableEq X] (S : Finset G) (k : ℕ) (x₀ : X) :
    (reach S k x₀ : Set X) = MulAction.orbit (Subgroup.closure (S : Set G)) x₀ ∨
      k + 1 ≤ (reach S k x₀).card := by
  induction k with
  | zero =>
    right
    simp [reach]
  | succ k ih =>
    rcases ih with heq | hcard
    · left
      apply Set.Subset.antisymm (reach_subset_orbit S (k + 1) x₀)
      rw [← heq]
      exact_mod_cast reach_subset_succ S k x₀
    · by_cases hstab : reach S (k + 1) x₀ = reach S k x₀
      · left
        rw [hstab]
        exact reach_stabilizes_at_orbit S k x₀ hstab
      · right
        have hlt : reach S k x₀ ⊂ reach S (k + 1) x₀ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨reach_subset_succ S k x₀, fun h => hstab h.symm⟩
        have hcard_lt : (reach S k x₀).card < (reach S (k + 1) x₀).card :=
          Finset.card_lt_card hlt
        omega

/-- **Lemma 6.1 (orbit growth)**: if the `⟨S⟩`-orbit of `x₀` has strictly more than `J`
elements (including the case of an infinite orbit), then words in `S` of length at most `J`
already reach at least `J + 1` distinct sheets. -/
theorem reach_card_ge_succ_of_orbit_gt [DecidableEq X] (S : Finset G) (J : ℕ) (x₀ : X)
    (hgt : (J : ℕ∞) < (MulAction.orbit (Subgroup.closure (S : Set G)) x₀).encard) :
    J + 1 ≤ (reach S J x₀).card := by
  rcases orbit_eq_reach_or_card_ge S J x₀ with heq | hcard
  · rw [← heq, Set.encard_coe_eq_coe_finsetCard] at hgt
    exact_mod_cast hgt
  · exact hcard

/-! ### 4. Mass-exhaustion finiteness & degree bound -/

/-- If the sheets reached in `≤ J` steps each carry mass `≥ δ` inside total mass `≤ 1` with
`(J + 1) * δ > 1`, then `reach S J x₀` already equals the full `⟨S⟩`-orbit and has
cardinality `≤ J`. -/
theorem orbit_eq_reach_and_card_le_of_mass_bound [DecidableEq X] (S : Finset G) (J : ℕ) (x₀ : X)
    (mass : X → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hJ : 1 < ((J + 1 : ℕ) : ℝ) * δ)
    (hmass_ge : ∀ x ∈ reach S J x₀, δ ≤ mass x)
    (hsum_le : ∑ x ∈ reach S J x₀, mass x ≤ 1) :
    (reach S J x₀ : Set X) = MulAction.orbit (Subgroup.closure (S : Set G)) x₀ ∧
      (reach S J x₀).card ≤ J := by
  have hcard_le : (reach S J x₀).card ≤ J := by
    by_contra hgt
    have hgt : J + 1 ≤ (reach S J x₀).card := Nat.succ_le_of_lt (not_le.mp hgt)
    have hcard_real : ((J + 1 : ℕ) : ℝ) ≤ ((reach S J x₀).card : ℝ) := by
      exact_mod_cast hgt
    have hsum_ge : ((reach S J x₀).card : ℝ) * δ ≤ ∑ x ∈ reach S J x₀, mass x := by
      calc ((reach S J x₀).card : ℝ) * δ
          = ∑ _x ∈ reach S J x₀, δ := by simp
        _ ≤ ∑ x ∈ reach S J x₀, mass x := Finset.sum_le_sum hmass_ge
    have hmul : ((J + 1 : ℕ) : ℝ) * δ ≤ ((reach S J x₀).card : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hcard_real hδ
    linarith
  rcases orbit_eq_reach_or_card_ge S J x₀ with heq | hge
  · exact ⟨heq, hcard_le⟩
  · omega

/-- **Lemma 6.1 (mass-exhaustion degree bound)**: under a finite generating set `S`, if the sheets
reached by words of length `≤ J` carry disjoint masses `≥ δ` summing to `≤ 1` with
`(J + 1) * δ > 1`, then the `⟨S⟩`-orbit of `x₀` is finite and has cardinality at most `J`. -/
theorem orbit_finite_and_card_le_of_mass_bound [DecidableEq X] (S : Finset G) (J : ℕ) (x₀ : X)
    (mass : X → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hJ : 1 < ((J + 1 : ℕ) : ℝ) * δ)
    (hmass_ge : ∀ x ∈ reach S J x₀, δ ≤ mass x)
    (hsum_le : ∑ x ∈ reach S J x₀, mass x ≤ 1) :
    (MulAction.orbit (Subgroup.closure (S : Set G)) x₀).Finite ∧
      (MulAction.orbit (Subgroup.closure (S : Set G)) x₀).ncard ≤ J := by
  obtain ⟨heq, hcard⟩ :=
    orbit_eq_reach_and_card_le_of_mass_bound S J x₀ mass δ hδ hJ hmass_ge hsum_le
  rw [← heq]
  exact ⟨Finset.finite_toSet _, by simpa [Set.ncard_coe_finset] using hcard⟩

/-! ### 5. Proper subgroup from infinite transitive monodromy -/

/-- **Lemma 6.1 (proper subgroup)**: if `G` acts transitively on an infinite set `X` (e.g. the
monodromy of `π₁(S_n)` on an infinite fiber of a connected covering `Y_n → S_n`), then any
subgroup `H ≤ G` having a finite orbit is a proper subgroup (`H ≠ ⊤`). -/
theorem subgroup_ne_top_of_finite_orbit_of_infinite_transitive
    [MulAction.IsPretransitive G X] [Infinite X]
    (H : Subgroup G) (x₀ : X) (hfin : (MulAction.orbit H x₀).Finite) :
    H ≠ ⊤ := by
  intro htop
  have huniv : MulAction.orbit H x₀ = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
    exact ⟨⟨g, htop.symm ▸ Subgroup.mem_top g⟩, rfl⟩
  rw [huniv] at hfin
  have : Finite X := Set.finite_univ_iff.mp hfin
  exact not_finite X

end OrbitGrowth

end Thurston.Core
