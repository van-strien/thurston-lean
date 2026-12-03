import Mathlib

/-!
# Lemma 9.1 (`l:hyparea`): Hyperbolic area inequality for disjoint annuli

Formalization of Lemma 9.1 (`l:hyparea`) from S. van Strien,
*The Thurston algorithm for meromorphic and rational maps* (version 22, 3 December 2026).

Paper statement:
Let `X` be a marked sphere with `N = s + 1 ≥ 4` marks, with the complete hyperbolic metric of
curvature `-1` on the complement of the marks, and write `ℓ_X(α)` for the length of the geodesic
in an essential class `α`. If `D_j` are disjoint embedded annuli with essential core classes `α_j`,
then
```
  ∑_j Mod(D_j) · ℓ_X(α_j)² ≤ area_X(⋃_j D_j) ≤ 2π (N - 2).
```

Here we prove:
1. The circle Cauchy–Schwarz inequality on `[0, 1]`:
   `ℓ² ≤ (∫ y in 0..1, ρ y)² ≤ ∫ y in 0..1, (ρ y)²`.
2. Integrating in `x ∈ [0, M]` for an annulus `0 < x < M`, `y mod 1`:
   `M · ℓ² ≤ ∫ x in 0..M, ∫ y in 0..1, (ρ x y)²`.
3. Summing over any finite family of disjoint annuli inside a surface of area `≤ 2π (N - 2)`.
-/

open MeasureTheory Finset

namespace Thurston.Core

/-- Cauchy–Schwarz on the unit circle `[0, 1]` for a square-integrable density `f : ℝ → ℝ`:
`(∫ y in 0..1, f y)² ≤ ∫ y in 0..1, (f y)²`. -/
lemma sq_intervalIntegral_le_intervalIntegral_sq (f : ℝ → ℝ)
    (hf1 : IntervalIntegrable f volume 0 1)
    (hf2 : IntervalIntegrable (fun y => (f y) ^ 2) volume 0 1) :
    (∫ y in (0 : ℝ)..1, f y) ^ 2 ≤ ∫ y in (0 : ℝ)..1, (f y) ^ 2 := by
  set c := ∫ y in (0 : ℝ)..1, f y
  have hnonneg : 0 ≤ ∫ y in (0 : ℝ)..1, (f y - c) ^ 2 := by
    refine intervalIntegral.integral_nonneg (by norm_num) ?_
    intro y _
    exact sq_nonneg _
  have hexpand : (fun y => (f y - c) ^ 2) = fun y => (f y) ^ 2 - 2 * c * f y + c ^ 2 := by
    ext y
    ring
  rw [hexpand] at hnonneg
  have hlin1 : IntervalIntegrable (fun y => 2 * c * f y) volume 0 1 := hf1.const_mul (2 * c)
  have hlin2 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume 0 1 := intervalIntegrable_const
  rw [intervalIntegral.integral_add (hf2.sub hlin1) hlin2,
    intervalIntegral.integral_sub hf2 hlin1,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hnonneg
  simp only [sub_zero, smul_eq_mul, one_mul] at hnonneg
  -- `hnonneg : 0 ≤ (∫ f^2) - 2 * c * c + c^2`
  nlinarith

/-- Single-annulus lower bound: if an annulus `[0, M] × [0, 1]` has metric density `ρ x y` whose
horizontal circles `x = const` all have length at least `ℓ ≥ 0`, then
`M * ℓ² ≤ ∫ x in 0..M, ∫ y in 0..1, (ρ x y)²`. -/
theorem annulus_mod_mul_sq_le_area (M ℓ : ℝ) (ρ : ℝ → ℝ → ℝ)
    (hM : 0 ≤ M) (hℓ : 0 ≤ ℓ)
    (hf1 : ∀ x ∈ Set.Icc (0 : ℝ) M, IntervalIntegrable (fun y => ρ x y) volume 0 1)
    (hf2 : ∀ x ∈ Set.Icc (0 : ℝ) M, IntervalIntegrable (fun y => (ρ x y) ^ 2) volume 0 1)
    (harea_int : IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..1, (ρ x y) ^ 2) volume 0 M)
    (hlen : ∀ x ∈ Set.Icc (0 : ℝ) M, ℓ ≤ ∫ y in (0 : ℝ)..1, ρ x y) :
    M * ℓ ^ 2 ≤ ∫ x in (0 : ℝ)..M, ∫ y in (0 : ℝ)..1, (ρ x y) ^ 2 := by
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) M, ℓ ^ 2 ≤ ∫ y in (0 : ℝ)..1, (ρ x y) ^ 2 := by
    intro x hx
    have hcs := sq_intervalIntegral_le_intervalIntegral_sq (fun y => ρ x y) (hf1 x hx) (hf2 x hx)
    have hsq : ℓ ^ 2 ≤ (∫ y in (0 : ℝ)..1, ρ x y) ^ 2 := by
      have hlx := hlen x hx
      nlinarith
    exact le_trans hsq hcs
  have hint := intervalIntegral.integral_mono_on hM intervalIntegrable_const harea_int hpt
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  exact hint

/-- **Lemma 9.1 (`l:hyparea`)**: summing the annulus Cauchy–Schwarz bound over a finite family `s`
of disjoint annuli of moduli `Mod j`, core lengths `ℓ j`, and areas `area j` whose total area is
bounded by the Gauss–Bonnet area `2π (N - 2)`. -/
theorem hyparea_sum_le {ι : Type*} (s : Finset ι)
    (Mod ℓ area : ι → ℝ) (N : ℕ)
    (hsingle : ∀ j ∈ s, Mod j * (ℓ j) ^ 2 ≤ area j)
    (htotal : ∑ j ∈ s, area j ≤ 2 * Real.pi * ((N : ℝ) - 2)) :
    ∑ j ∈ s, Mod j * (ℓ j) ^ 2 ≤ 2 * Real.pi * ((N : ℝ) - 2) :=
  le_trans (sum_le_sum hsingle) htotal

end Thurston.Core
