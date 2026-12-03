import Mathlib

/-!
# Proposition 4.7 (`p:vertical-gen`) & Proposition 4.8 (`l:cylinder-levy`)

Formalization of Step 5 and the spectral radius conclusion of Proposition 4.7 (`p:vertical-gen`),
together with Proposition 4.8 (`l:cylinder-levy`), from S. van Strien,
*The Thurston algorithm for meromorphic and rational maps* (version 22, 3 December 2026):

> **Proposition 4.7 (`p:vertical-gen`):** Let `Λ` be the cylinder cores together with their
> essential closed lifts at all depths, and `m ∈ ℝ^Λ` the vector of initial moduli, extended by
> zero. Then for each core `γ` of width `w_γ`,
> `∑_{λ ∈ Λ} (M_Λ^k m)_λ ≥ w_γ^2 / (4 C)` (`k ≥ 1`).
> In particular `ρ(M_Λ) ≥ 1`, so `Λ` is a Thurston obstruction.
>
> **Proposition 4.8 (`l:cylinder-levy`):** By Proposition 4.7, `ρ(M_Λ) ≥ 1`. By the Matrix Lemma,
> `f` has a Levy cycle.

The file is organized into three pure-Mathlib sections:

1. **Cauchy–Schwarz cylinder energy bound (`vertical_cylinder_modulus_sum_ge`,
   `vertical_cylinder_modulus_tsum_ge`, `vertical_cylinder_double_cover_sum_ge`,
   `vertical_cylinder_double_cover_tsum_ge`)**:
   Both finite (`Finset`) and summable (`tsum`) versions of Step 5's inequality
   `1 ≤ ‖θ‖_2^2 · ∑ Mod(C̃) ≤ (2 C / w^2) · ∑ Mod(C̃)`, including automatic absolute summability
   `summable_abs_of_sq_le_mul` and the double-cover halving step `w^2 / (4 C) ≤ S`.
2. **Spectral radius and matrix powers (`tendsto_pow_zero_of_spectralRadius_lt_one`,
   `tendsto_pow_real_zero_of_spectralRadius_lt_one`,
   `tendsto_pow_mulVec_zero_of_spectralRadius_lt_one`,
   `spectralRadius_ge_one_of_pow_mulVec_sum_ge`)**:
   Using Gelfand's spectral radius formula on `Matrix Λ Λ ℂ` with the operator norm,
   `spectralRadius ℂ A < 1` implies `(A ^ k) i j → 0` for all `i, j : Λ`. Consequently, a
   uniform positive lower bound `c ≤ ∑ α, ((M ^ k).mulVec m) α` for all `k ≥ 1` forces
   `1 ≤ spectralRadius ℂ (M.map (algebraMap ℝ ℂ))`.
3. **Combined Propositions 4.7 & 4.8 (`vertical_cylinder_obstruction`,
   `cylinder_gives_levy_cycle`)**:
   Combines the Step 5 modulus bound at every depth `k ≥ 1` with the spectral radius theorem,
   and deduces a Levy cycle from any Matrix Lemma implication `¬ HasLevy → ρ(M) < 1`.
-/

open Finset Filter Topology Matrix

namespace Thurston.Core

/-! ## Part 1: Cauchy–Schwarz cylinder energy bound (Proposition 4.7, Step 5) -/

section CylinderEnergy

/-- Finite Cauchy–Schwarz inequality for cylinder periods `b i`, moduli `mod i ≥ 0`, and
`L^2`-energies `E i ≥ 0` satisfying `b i ^ 2 ≤ mod i * E i`. -/
theorem cauchy_schwarz_cylinder_sum {ι : Type*} (s : Finset ι) (b mod E : ι → ℝ)
    (hmod : ∀ i ∈ s, 0 ≤ mod i) (hE : ∀ i ∈ s, 0 ≤ E i)
    (hb : ∀ i ∈ s, b i ^ 2 ≤ mod i * E i) :
    (∑ i ∈ s, |b i|) ^ 2 ≤ (∑ i ∈ s, mod i) * (∑ i ∈ s, E i) := by
  have hstep : ∀ i ∈ s, |b i| ≤ Real.sqrt (mod i) * Real.sqrt (E i) := by
    intro i hi
    calc
      |b i| = Real.sqrt (b i ^ 2) := (Real.sqrt_sq_eq_abs (b i)).symm
      _ ≤ Real.sqrt (mod i * E i) := Real.sqrt_le_sqrt (hb i hi)
      _ = Real.sqrt (mod i) * Real.sqrt (E i) := Real.sqrt_mul (hmod i hi) (E i)
  have hsum_le : ∑ i ∈ s, |b i| ≤ ∑ i ∈ s, Real.sqrt (mod i) * Real.sqrt (E i) :=
    Finset.sum_le_sum hstep
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, |b i| := Finset.sum_nonneg fun i _ => abs_nonneg (b i)
  have hsq_le : (∑ i ∈ s, |b i|) ^ 2 ≤ (∑ i ∈ s, Real.sqrt (mod i) * Real.sqrt (E i)) ^ 2 := by
    nlinarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (mod i))
    (fun i => Real.sqrt (E i))
  have hmod_sq : ∑ i ∈ s, Real.sqrt (mod i) ^ 2 = ∑ i ∈ s, mod i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hmod i hi)
  have hE_sq : ∑ i ∈ s, Real.sqrt (E i) ^ 2 = ∑ i ∈ s, E i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hE i hi)
  rw [hmod_sq, hE_sq] at hcs
  exact le_trans hsq_le hcs

/-- **Proposition 4.7, Step 5 (finite version)**:
Summing `b i ^ 2 ≤ mod i * E i` over a finite family `s` of disjoint torus cylinders with
`∑ |b i| ≥ 1` and total energy `∑ E i ≤ 2 C / w^2` gives `∑ mod i ≥ w^2 / (2 C)`. -/
theorem vertical_cylinder_modulus_sum_ge {ι : Type*} (s : Finset ι) (b mod E : ι → ℝ)
    (C w : ℝ) (hC : 0 < C) (hw : 0 < w)
    (hmod : ∀ i ∈ s, 0 ≤ mod i) (hE : ∀ i ∈ s, 0 ≤ E i)
    (hb : ∀ i ∈ s, b i ^ 2 ≤ mod i * E i)
    (hsum_b : 1 ≤ ∑ i ∈ s, |b i|)
    (hsum_E : ∑ i ∈ s, E i ≤ 2 * C / w ^ 2) :
    w ^ 2 / (2 * C) ≤ ∑ i ∈ s, mod i := by
  have hcs := cauchy_schwarz_cylinder_sum s b mod E hmod hE hb
  have hmod_nonneg : 0 ≤ ∑ i ∈ s, mod i := Finset.sum_nonneg hmod
  have h1 : (1 : ℝ) ≤ (∑ i ∈ s, |b i|) ^ 2 := by nlinarith
  have h2 : (1 : ℝ) ≤ (∑ i ∈ s, mod i) * (2 * C / w ^ 2) :=
    le_trans (le_trans h1 hcs) (mul_le_mul_of_nonneg_left hsum_E hmod_nonneg)
  have h2C : 0 < 2 * C := by positivity
  have hw2 : 0 < w ^ 2 := by positivity
  rw [div_le_iff₀ h2C]
  have h3 : w ^ 2 ≤ (∑ i ∈ s, mod i) * (2 * C) := by
    have hmul := mul_le_mul_of_nonneg_right h2 hw2.le
    have hsimp : (∑ i ∈ s, mod i) * (2 * C / w ^ 2) * w ^ 2 = (∑ i ∈ s, mod i) * (2 * C) := by
      field_simp
    linarith
  linarith

/-- **Proposition 4.7, Step 5 (finite double-cover halving)**:
If each closed lift on the source sphere produces two torus cylinders of its modulus, so
`∑ i ∈ s, mod i ≤ 2 * S`, then `w^2 / (4 C) ≤ S`. -/
theorem vertical_cylinder_double_cover_sum_ge {ι : Type*} (s : Finset ι) (b mod E : ι → ℝ)
    (C w S : ℝ) (hC : 0 < C) (hw : 0 < w)
    (hmod : ∀ i ∈ s, 0 ≤ mod i) (hE : ∀ i ∈ s, 0 ≤ E i)
    (hb : ∀ i ∈ s, b i ^ 2 ≤ mod i * E i)
    (hsum_b : 1 ≤ ∑ i ∈ s, |b i|)
    (hsum_E : ∑ i ∈ s, E i ≤ 2 * C / w ^ 2)
    (hdouble : ∑ i ∈ s, mod i ≤ 2 * S) :
    w ^ 2 / (4 * C) ≤ S := by
  have hge := vertical_cylinder_modulus_sum_ge s b mod E C w hC hw hmod hE hb hsum_b hsum_E
  have h4C : 0 < 4 * C := by positivity
  have h2C : 0 < 2 * C := by positivity
  rw [div_le_iff₀ h4C]
  rw [div_le_iff₀ h2C] at hge
  nlinarith

/-- Absolute summability of the period contributions `|b i|` from `b i ^ 2 ≤ mod i * E i` and
summability of `mod` and `E`. -/
theorem summable_abs_of_sq_le_mul {ι : Type*} (b mod E : ι → ℝ)
    (hmod : ∀ i, 0 ≤ mod i) (hE : ∀ i, 0 ≤ E i)
    (hb : ∀ i, b i ^ 2 ≤ mod i * E i)
    (hmod_sum : Summable mod) (hE_sum : Summable E) :
    Summable fun i => |b i| := by
  refine Summable.of_nonneg_of_le (fun i => abs_nonneg (b i)) (fun i => ?_)
    ((hmod_sum.add hE_sum).div_const 2)
  have hsq : |b i| ^ 2 ≤ ((mod i + E i) / 2) ^ 2 := by
    have h1 : |b i| ^ 2 = b i ^ 2 := sq_abs (b i)
    have h2 : mod i * E i ≤ ((mod i + E i) / 2) ^ 2 := by nlinarith [sq_nonneg (mod i - E i)]
    linarith [hb i]
  have hnn : 0 ≤ (mod i + E i) / 2 := by linarith [hmod i, hE i]
  nlinarith [abs_nonneg (b i)]

/-- Countable / summable Cauchy–Schwarz inequality for cylinder periods `b i`, moduli `mod i ≥ 0`,
and `L^2`-energies `E i ≥ 0` satisfying `b i ^ 2 ≤ mod i * E i`. -/
theorem cauchy_schwarz_cylinder_tsum {ι : Type*} (b mod E : ι → ℝ)
    (hmod : ∀ i, 0 ≤ mod i) (hE : ∀ i, 0 ≤ E i)
    (hb : ∀ i, b i ^ 2 ≤ mod i * E i)
    (hmod_sum : Summable mod) (hE_sum : Summable E) :
    (∑' i, |b i|) ^ 2 ≤ (∑' i, mod i) * (∑' i, E i) := by
  have hb_sum : Summable fun i => |b i| :=
    summable_abs_of_sq_le_mul b mod E hmod hE hb hmod_sum hE_sum
  have hlim : Tendsto (fun s : Finset ι => (∑ i ∈ s, |b i|) ^ 2) atTop (𝓝 ((∑' i, |b i|) ^ 2)) :=
    hb_sum.hasSum.pow 2
  refine le_of_tendsto hlim (Eventually.of_forall fun s => ?_)
  have hcs := cauchy_schwarz_cylinder_sum s b mod E (fun i _ => hmod i) (fun i _ => hE i)
    (fun i _ => hb i)
  have hmod_le : ∑ i ∈ s, mod i ≤ ∑' i, mod i := hmod_sum.sum_le_tsum s (fun i _ => hmod i)
  have hE_le : ∑ i ∈ s, E i ≤ ∑' i, E i := hE_sum.sum_le_tsum s (fun i _ => hE i)
  have hmod_nn : 0 ≤ ∑ i ∈ s, mod i := Finset.sum_nonneg fun i _ => hmod i
  exact le_trans hcs (mul_le_mul hmod_le hE_le (Finset.sum_nonneg fun i _ => hE i)
    (le_trans hmod_nn hmod_le))

/-- **Proposition 4.7, Step 5 (`tsum` version)**:
Summing `b i ^ 2 ≤ mod i * E i` over any summable family of disjoint torus cylinders with
`∑' |b i| ≥ 1` and total energy `∑' E i ≤ 2 C / w^2` gives `∑' mod i ≥ w^2 / (2 C)`. -/
theorem vertical_cylinder_modulus_tsum_ge {ι : Type*} (b mod E : ι → ℝ)
    (C w : ℝ) (hC : 0 < C) (hw : 0 < w)
    (hmod : ∀ i, 0 ≤ mod i) (hE : ∀ i, 0 ≤ E i)
    (hb : ∀ i, b i ^ 2 ≤ mod i * E i)
    (hmod_sum : Summable mod) (hE_sum : Summable E)
    (hsum_b : 1 ≤ ∑' i, |b i|)
    (hsum_E : ∑' i, E i ≤ 2 * C / w ^ 2) :
    w ^ 2 / (2 * C) ≤ ∑' i, mod i := by
  have hcs := cauchy_schwarz_cylinder_tsum b mod E hmod hE hb hmod_sum hE_sum
  have hmod_nonneg : 0 ≤ ∑' i, mod i := tsum_nonneg hmod
  have h1 : (1 : ℝ) ≤ (∑' i, |b i|) ^ 2 := by nlinarith
  have h2 : (1 : ℝ) ≤ (∑' i, mod i) * (2 * C / w ^ 2) :=
    le_trans (le_trans h1 hcs) (mul_le_mul_of_nonneg_left hsum_E hmod_nonneg)
  have h2C : 0 < 2 * C := by positivity
  have hw2 : 0 < w ^ 2 := by positivity
  rw [div_le_iff₀ h2C]
  have h3 : w ^ 2 ≤ (∑' i, mod i) * (2 * C) := by
    have hmul := mul_le_mul_of_nonneg_right h2 hw2.le
    have hsimp : (∑' i, mod i) * (2 * C / w ^ 2) * w ^ 2 = (∑' i, mod i) * (2 * C) := by
      field_simp
    linarith
  linarith

/-- **Proposition 4.7, Step 5 (`tsum` double-cover halving)**:
Combining `vertical_cylinder_modulus_tsum_ge` with the double-cover bound `∑' i, mod i ≤ 2 * S`
yields `w^2 / (4 C) ≤ S`. -/
theorem vertical_cylinder_double_cover_tsum_ge {ι : Type*} (b mod E : ι → ℝ)
    (C w S : ℝ) (hC : 0 < C) (hw : 0 < w)
    (hmod : ∀ i, 0 ≤ mod i) (hE : ∀ i, 0 ≤ E i)
    (hb : ∀ i, b i ^ 2 ≤ mod i * E i)
    (hmod_sum : Summable mod) (hE_sum : Summable E)
    (hsum_b : 1 ≤ ∑' i, |b i|)
    (hsum_E : ∑' i, E i ≤ 2 * C / w ^ 2)
    (hdouble : ∑' i, mod i ≤ 2 * S) :
    w ^ 2 / (4 * C) ≤ S := by
  have hge := vertical_cylinder_modulus_tsum_ge b mod E C w hC hw hmod hE hb
    hmod_sum hE_sum hsum_b hsum_E
  have h4C : 0 < 4 * C := by positivity
  have h2C : 0 < 2 * C := by positivity
  rw [div_le_iff₀ h4C]
  rw [div_le_iff₀ h2C] at hge
  nlinarith

end CylinderEnergy

/-! ## Part 2: Spectral radius `< 1` implies `M^k → 0`, and lower bound `ρ(M) ≥ 1` -/

section SpectralRadius

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- If a complex square matrix `A` has `spectralRadius ℂ A < 1`, then every entry `(A ^ k) i j`
tends to `0` as `k → ∞`. -/
theorem tendsto_pow_zero_of_spectralRadius_lt_one
    (A : Matrix Λ Λ ℂ) (hρ : spectralRadius ℂ A < 1) (i j : Λ) :
    Tendsto (fun k : ℕ => (A ^ k) i j) atTop (𝓝 0) := by
  let _ : NormedRing (Matrix Λ Λ ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix Λ Λ ℂ) := Matrix.linftyOpNormedAlgebra
  have hne_top : spectralRadius ℂ A ≠ ⊤ := ne_top_of_lt hρ
  set r : ℝ := (spectralRadius ℂ A).toReal
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hr1 : r < 1 := by
    have h := (ENNReal.toReal_lt_toReal hne_top ENNReal.one_ne_top).mpr hρ
    simpa [r] using h
  set q : ℝ := (r + 1) / 2 with hq
  have hq0 : 0 ≤ q := by linarith
  have hq_pos : 0 < q := by linarith
  have hrq : r < q := by linarith
  have hq1 : q < 1 := by linarith
  have hρq : spectralRadius ℂ A < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_toReal hne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hrq
  have hgelfand :
      Tendsto (fun n : ℕ => (‖A ^ n‖₊ : ENNReal) ^ (1 / (n : ℝ))) atTop
        (𝓝 (spectralRadius ℂ A)) :=
    spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius A
  have hev_lt : ∀ᶠ n : ℕ in atTop, (‖A ^ n‖₊ : ENNReal) ^ (1 / (n : ℝ)) < ENNReal.ofReal q :=
    hgelfand.eventually (Iio_mem_nhds hρq)
  have hev_norm : ∀ᶠ n : ℕ in atTop, ‖(A ^ n) i j‖ ≤ q ^ n := by
    filter_upwards [hev_lt, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hpow_le :
        ((‖A ^ n‖₊ : ENNReal) ^ (1 / (n : ℝ))) ^ (n : ℝ) ≤ (ENNReal.ofReal q) ^ (n : ℝ) :=
      ENNReal.rpow_le_rpow hn.le hn_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hn_ne, ENNReal.rpow_one,
      ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hq0] at hpow_le
    have hmat_le : ‖A ^ n‖ ≤ q ^ n := by
      have hreal := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hpow_le
      simpa [ENNReal.toReal_ofReal (pow_nonneg hq0 n)] using hreal
    have hentry_le : ‖(A ^ n) i j‖ ≤ ‖A ^ n‖ := by
      have hsum : ‖(A ^ n) i j‖ ≤ ∑ k, ‖(A ^ n) i k‖ :=
        Finset.single_le_sum (fun k _ => norm_nonneg ((A ^ n) i k)) (Finset.mem_univ j)
      have hsup : ∑ k, ‖(A ^ n) i k‖ ≤ ‖A ^ n‖ := by
        rw [Matrix.linfty_opNorm_def]
        have hnn : (∑ k, ‖(A ^ n) i k‖₊) ≤ Finset.univ.sup fun a => ∑ k, ‖(A ^ n) a k‖₊ :=
          Finset.le_sup (f := fun a => ∑ k, ‖(A ^ n) a k‖₊) (Finset.mem_univ i)
        simpa [NNReal.coe_sum] using NNReal.coe_le_coe.mpr hnn
      exact le_trans hsum hsup
    exact le_trans hentry_le hmat_le
  exact squeeze_zero_norm' hev_norm (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)

/-- Real-matrix corollary: if `spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1`, then every entry
`(M ^ k) i j` tends to `0` as `k → ∞`. -/
theorem tendsto_pow_real_zero_of_spectralRadius_lt_one
    (M : Matrix Λ Λ ℝ) (hρ : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1) (i j : Λ) :
    Tendsto (fun k : ℕ => (M ^ k) i j) atTop (𝓝 0) := by
  have hC := tendsto_pow_zero_of_spectralRadius_lt_one (M.map (algebraMap ℝ ℂ)) hρ i j
  have hnorm : Tendsto (fun k : ℕ => ‖(M ^ k) i j‖) atTop (𝓝 0) := by
    have hCnorm : Tendsto (fun k : ℕ => ‖((M.map (algebraMap ℝ ℂ)) ^ k) i j‖) atTop (𝓝 0) := by
      simpa using hC.norm
    refine hCnorm.congr fun k => ?_
    have hpow_map : (M.map (algebraMap ℝ ℂ)) ^ k = (M ^ k).map (algebraMap ℝ ℂ) := by
      simpa [RingHom.mapMatrix_apply] using
        (map_pow (RingHom.mapMatrix (algebraMap ℝ ℂ)) M k).symm
    rw [hpow_map, Matrix.map_apply, Complex.coe_algebraMap, Complex.norm_real]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

private lemma tendsto_finset_sum_real {κ : Type*} (s : Finset κ) (f : κ → ℕ → ℝ) (a : κ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hfx : Tendsto (f x) atTop (𝓝 (a x)) := hf x (mem_insert_self x s)
    have hfs : Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) :=
      ih fun i hi => hf i (mem_insert_of_mem hi)
    simpa [sum_insert hx] using hfx.add hfs

/-- If `spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1`, then `((M ^ k).mulVec m) α → 0` for every
vector `m : Λ → ℝ` and coordinate `α : Λ`. -/
theorem tendsto_pow_mulVec_zero_of_spectralRadius_lt_one
    (M : Matrix Λ Λ ℝ) (m : Λ → ℝ)
    (hρ : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1) (α : Λ) :
    Tendsto (fun k : ℕ => ((M ^ k).mulVec m) α) atTop (𝓝 0) := by
  have hterm : ∀ β ∈ (Finset.univ : Finset Λ),
      Tendsto (fun k : ℕ => (M ^ k) α β * m β) atTop (𝓝 0) := by
    intro β _
    simpa using (tendsto_pow_real_zero_of_spectralRadius_lt_one M hρ α β).mul_const (m β)
  simpa [Matrix.mulVec, dotProduct] using
    tendsto_finset_sum_real Finset.univ (fun β k => (M ^ k) α β * m β) (fun _ => 0) hterm

/-- **Proposition 4.7, spectral radius conclusion**:
If `M : Matrix Λ Λ ℝ`, `m : Λ → ℝ`, and `c > 0` satisfy `c ≤ ∑ α, ((M ^ k).mulVec m) α` for all
`k ≥ 1`, then `1 ≤ spectralRadius ℂ (M.map (algebraMap ℝ ℂ))`. -/
theorem spectralRadius_ge_one_of_pow_mulVec_sum_ge
    (M : Matrix Λ Λ ℝ) (m : Λ → ℝ) (c : ℝ) (hc : 0 < c)
    (hbound : ∀ k : ℕ, 1 ≤ k → c ≤ ∑ α, ((M ^ k).mulVec m) α) :
    1 ≤ spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) := by
  by_contra hlt
  push Not at hlt
  have hlim : Tendsto (fun k : ℕ => ∑ α, ((M ^ k).mulVec m) α) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum_real Finset.univ
      (fun α k => ((M ^ k).mulVec m) α) (fun _ => 0)
      fun α _ => tendsto_pow_mulVec_zero_of_spectralRadius_lt_one M m hlt α
  have hle0 : c ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact hbound k hk)
  linarith

end SpectralRadius

/-! ## Part 3: Combined Propositions 4.7 (`p:vertical-gen`) and 4.8 (`l:cylinder-levy`) -/

section Propositions

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- **Proposition 4.7 (`p:vertical-gen`, Step 5 & spectral radius lower bound)**:
Given a finite multicurve matrix `M : Matrix Λ Λ ℝ`, initial modulus vector `m : Λ → ℝ`, core
width `w > 0`, distortion constant `C > 0`, and at every depth `k ≥ 1` a summable family of
disjoint torus cylinders satisfying the Step 5 period/energy bounds and the double-cover modulus
bound `∑' i, mod k i ≤ 2 * ∑ α, ((M ^ k).mulVec m) α`, we conclude both:
1. `w ^ 2 / (4 * C) ≤ ∑ α, ((M ^ k).mulVec m) α` for all `k ≥ 1`, and
2. `1 ≤ spectralRadius ℂ (M.map (algebraMap ℝ ℂ))`. -/
theorem vertical_cylinder_obstruction
    (M : Matrix Λ Λ ℝ) (m : Λ → ℝ) (C w : ℝ) (hC : 0 < C) (hw : 0 < w)
    (ι : ℕ → Type*) (b mod E : ∀ k, ι k → ℝ)
    (hmod : ∀ k, 1 ≤ k → ∀ i, 0 ≤ mod k i)
    (hE : ∀ k, 1 ≤ k → ∀ i, 0 ≤ E k i)
    (hb : ∀ k, 1 ≤ k → ∀ i, b k i ^ 2 ≤ mod k i * E k i)
    (hmod_sum : ∀ k, 1 ≤ k → Summable (mod k))
    (hE_sum : ∀ k, 1 ≤ k → Summable (E k))
    (hsum_b : ∀ k, 1 ≤ k → 1 ≤ ∑' i, |b k i|)
    (hsum_E : ∀ k, 1 ≤ k → ∑' i, E k i ≤ 2 * C / w ^ 2)
    (hdouble : ∀ k, 1 ≤ k → ∑' i, mod k i ≤ 2 * ∑ α, ((M ^ k).mulVec m) α) :
    (∀ k : ℕ, 1 ≤ k → w ^ 2 / (4 * C) ≤ ∑ α, ((M ^ k).mulVec m) α) ∧
      1 ≤ spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) := by
  have hbound : ∀ k : ℕ, 1 ≤ k → w ^ 2 / (4 * C) ≤ ∑ α, ((M ^ k).mulVec m) α := by
    intro k hk
    exact vertical_cylinder_double_cover_tsum_ge (b k) (mod k) (E k) C w
      (∑ α, ((M ^ k).mulVec m) α) hC hw (hmod k hk) (hE k hk) (hb k hk)
      (hmod_sum k hk) (hE_sum k hk) (hsum_b k hk) (hsum_E k hk) (hdouble k hk)
  have hpos : 0 < w ^ 2 / (4 * C) := by positivity
  exact ⟨hbound, spectralRadius_ge_one_of_pow_mulVec_sum_ge M m (w ^ 2 / (4 * C)) hpos hbound⟩

/-- **Proposition 4.8 (`l:cylinder-levy`)**:
Combining Proposition 4.7 (`vertical_cylinder_obstruction`) with the Matrix Lemma
(`¬ HasLevy → spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1`), the existence of a positive-width
vertical cylinder implies `HasLevy`. -/
theorem cylinder_gives_levy_cycle
    (M : Matrix Λ Λ ℝ) (m : Λ → ℝ) (C w : ℝ) (hC : 0 < C) (hw : 0 < w)
    (ι : ℕ → Type*) (b mod E : ∀ k, ι k → ℝ)
    (hmod : ∀ k, 1 ≤ k → ∀ i, 0 ≤ mod k i)
    (hE : ∀ k, 1 ≤ k → ∀ i, 0 ≤ E k i)
    (hb : ∀ k, 1 ≤ k → ∀ i, b k i ^ 2 ≤ mod k i * E k i)
    (hmod_sum : ∀ k, 1 ≤ k → Summable (mod k))
    (hE_sum : ∀ k, 1 ≤ k → Summable (E k))
    (hsum_b : ∀ k, 1 ≤ k → 1 ≤ ∑' i, |b k i|)
    (hsum_E : ∀ k, 1 ≤ k → ∑' i, E k i ≤ 2 * C / w ^ 2)
    (hdouble : ∀ k, 1 ≤ k → ∑' i, mod k i ≤ 2 * ∑ α, ((M ^ k).mulVec m) α)
    {HasLevy : Prop}
    (hMatrixLemma : ¬ HasLevy → spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1) :
    HasLevy := by
  by_contra hno
  have hge := (vertical_cylinder_obstruction M m C w hC hw ι b mod E
    hmod hE hb hmod_sum hE_sum hsum_b hsum_E hdouble).2
  exact not_lt_of_ge hge (hMatrixLemma hno)

/-- Sanity check: for the `1 × 1` identity matrix `!![1]` with initial modulus `m = ![1]` and a
single torus cylinder at each depth with `b = 1`, `mod = 1`, `E = 1`, Proposition 4.7 yields both
the `1 / 4` lower bound and `1 ≤ spectralRadius ℂ (!![1].map (algebraMap ℝ ℂ))`. -/
example :
    (∀ k : ℕ, 1 ≤ k → (1 : ℝ) ^ 2 / (4 * 1) ≤ ∑ α : Fin 1, (((!![(1 : ℝ)] ^ k).mulVec ![1]) α)) ∧
      1 ≤ spectralRadius ℂ ((!![(1 : ℝ)]).map (algebraMap ℝ ℂ)) := by
  refine vertical_cylinder_obstruction !![(1 : ℝ)] ![1] 1 1 one_pos one_pos
    (fun _ => Unit) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
    (fun _ _ _ => zero_le_one) (fun _ _ _ => zero_le_one) (fun _ _ _ => by norm_num)
    (fun _ _ => Summable.of_finite) (fun _ _ => Summable.of_finite)
    (fun _ _ => by simp) (fun _ _ => by norm_num) (fun k _ => ?_)
  have h1 : (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp
  rw [h1, one_pow, Matrix.one_mulVec]
  norm_num

end Propositions

end Thurston.Core
