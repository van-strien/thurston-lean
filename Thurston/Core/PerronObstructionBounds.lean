import Mathlib

/-!
# Proposition 9.2 (`p:necessity-obstruction`) & Proposition 12.2 (`prop:ep-matrix`)

Formalization of the linear-algebraic and asymptotic obstruction arguments in S. van Strien,
*The Thurston algorithm for meromorphic and rational maps* (version 22, 3 December 2026):

1. **Proposition 9.2 (`p:necessity-obstruction`)**:
   If a finite nonnegative matrix `M` has a nonnegative nonzero eigenvector `M v = ρ v` with
   `ρ ≥ 1`, then `(M^j) v = ρ^j v`, and the hyperbolic area bound
   `R · ρ^j · ∑_α v_α ℓ_j(α)² ≤ C` cannot hold for all `R > 0` and `j ≥ 0` when
   `ℓ_j(α) → ℓ_*(α) > 0` as `j → ∞` (excluding both `ρ > 1` and `ρ = 1`).

2. **Proposition 12.2 (`prop:ep-matrix`)**:
   If a finite nonnegative matrix `M` satisfies
   `∑_α ℓ_α² · ((M^n) m)_α ≤ C` for all `n ≥ 1`, where every `ℓ_α > 0` and every `m_β > 0`,
   then:
   - all entries of all powers `M^n` are uniformly bounded (`(M^n) α β ≤ B`);
   - consequently, every nonnegative nonzero eigenvector `M v = ρ v` satisfies `ρ ≤ 1`.
-/

open Finset Filter Topology Matrix

namespace Thurston.Core

section MatrixPowers

variable {ι : Type*} [Fintype ι]

/-- Nonnegativity is preserved under matrix multiplication. -/
lemma mul_nonneg_entries {A B : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    ∀ i j, 0 ≤ (A * B) i j := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

/-- Every power `M^n` of an entrywise nonnegative matrix is entrywise nonnegative. -/
lemma pow_nonneg_entries [DecidableEq ι] (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) :
    ∀ n i j, 0 ≤ (M ^ n) i j
  | 0, i, j => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | n + 1, i, j => by
    rw [pow_succ]
    exact mul_nonneg_entries (pow_nonneg_entries M hM n) hM i j

/-- Iterating an eigenvector equation `M v = ρ v` gives `(M^n) v = ρ^n v`. -/
lemma pow_mulVec_of_mulVec_eq [DecidableEq ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) (ρ : ℝ)
    (hv : M.mulVec v = ρ • v) :
    ∀ n : ℕ, (M ^ n).mulVec v = (ρ ^ n) • v
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul,
      pow_mulVec_of_mulVec_eq M v ρ hv n, smul_smul, mul_comm, pow_succ]

end MatrixPowers

section NecessityObstruction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma tendsto_sum_real {κ : Type*} {s : Finset κ} {f : κ → ℕ → ℝ} {a : κ → ℝ}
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

/-- **Proposition 9.2 (`p:necessity-obstruction`)**:
If `M v = ρ v` with `v ≥ 0`, `v ≠ 0`, `ρ ≥ 1`, and the lengths `ℓ j α` converge to `ℓ_star α > 0`,
then the area bound `R * ∑_α ((M^j) v)_α * (ℓ j α)² ≤ C` cannot hold for every `R > 0` and every
`j : ℕ`. This excludes obstructions with `ρ = 1` as well as `ρ > 1`. -/
theorem necessity_no_obstruction
    (M : Matrix ι ι ℝ) (v : ι → ℝ) (ρ C : ℝ)
    (ℓ : ℕ → ι → ℝ) (ℓ_star : ι → ℝ)
    (hv_nonneg : ∀ α, 0 ≤ v α)
    (hv_ne : v ≠ 0)
    (heig : M.mulVec v = ρ • v)
    (hρ : 1 ≤ ρ)
    (hℓ_pos : ∀ α, 0 < ℓ_star α)
    (hℓ_lim : ∀ α, Tendsto (fun j => ℓ j α) atTop (𝓝 (ℓ_star α)))
    (hbound : ∀ R : ℝ, 0 < R → ∀ j : ℕ,
      R * ∑ α, ((M ^ j).mulVec v) α * (ℓ j α) ^ 2 ≤ C) :
    False := by
  obtain ⟨α0, hα0_ne⟩ : ∃ α0, v α0 ≠ 0 := Function.ne_iff.mp hv_ne
  have hα0_pos : 0 < v α0 := lt_of_le_of_ne (hv_nonneg α0) (Ne.symm hα0_ne)
  set S : ℝ := ∑ α, v α * (ℓ_star α) ^ 2
  have hS_pos : 0 < S := by
    refine Finset.sum_pos' (fun α _ => mul_nonneg (hv_nonneg α) (sq_nonneg _)) ?_
    exact ⟨α0, mem_univ α0, mul_pos hα0_pos (sq_pos_of_pos (hℓ_pos α0))⟩
  have hlim_sum : Tendsto (fun j => ∑ α, v α * (ℓ j α) ^ 2) atTop (𝓝 S) :=
    tendsto_sum_real fun α _ => tendsto_const_nhds.mul ((hℓ_lim α).pow 2)
  have hRS_le : ∀ R : ℝ, 0 < R → R * S ≤ C := by
    intro R hR
    have hlim_R : Tendsto (fun j => R * ∑ α, v α * (ℓ j α) ^ 2) atTop (𝓝 (R * S)) :=
      tendsto_const_nhds.mul hlim_sum
    refine le_of_tendsto hlim_R (Eventually.of_forall fun j => ?_)
    have hpow := pow_mulVec_of_mulVec_eq M v ρ heig j
    have hsum_eq :
        ∑ α, ((M ^ j).mulVec v) α * (ℓ j α) ^ 2 =
          ρ ^ j * ∑ α, v α * (ℓ j α) ^ 2 := by
      rw [hpow, Finset.mul_sum]
      refine sum_congr rfl fun α _ => ?_
      simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hbj := hbound R hR j
    rw [hsum_eq] at hbj
    have hρj : (1 : ℝ) ≤ ρ ^ j := one_le_pow₀ hρ
    have hsum_nn : 0 ≤ ∑ α, v α * (ℓ j α) ^ 2 :=
      sum_nonneg fun α _ => mul_nonneg (hv_nonneg α) (sq_nonneg _)
    have hmono : R * ∑ α, v α * (ℓ j α) ^ 2 ≤ R * (ρ ^ j * ∑ α, v α * (ℓ j α) ^ 2) := by
      have : ∑ α, v α * (ℓ j α) ^ 2 ≤ ρ ^ j * ∑ α, v α * (ℓ j α) ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right hρj hsum_nn
      exact mul_le_mul_of_nonneg_left this hR.le
    exact le_trans hmono hbj
  have hR_pos : 0 < (|C| + 1) / S := div_pos (by positivity) hS_pos
  have hcontra := hRS_le ((|C| + 1) / S) hR_pos
  rw [div_mul_cancel₀ _ hS_pos.ne'] at hcontra
  have hle_abs : C ≤ |C| := le_abs_self C
  linarith

end NecessityObstruction

section EpsteinMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Proposition 12.2 (`prop:ep-matrix`), part 1**:
If `M` is entrywise nonnegative, `ℓ α > 0`, `m β > 0`, and
`∑_α (ℓ α)² * ((M^n) m)_α ≤ C` for all `n ≥ 1`, then every entry `(M^n) α β` is bounded by
`C / ((ℓ α)² * m β)` for all `n ≥ 1`. -/
theorem ep_matrix_entries_bounded
    (M : Matrix ι ι ℝ) (m ℓ : ι → ℝ) (C : ℝ)
    (hM : ∀ α β, 0 ≤ M α β)
    (hm : ∀ β, 0 < m β)
    (hℓ : ∀ α, 0 < ℓ α)
    (hbound : ∀ n : ℕ, 1 ≤ n → ∑ α, (ℓ α) ^ 2 * ((M ^ n).mulVec m) α ≤ C) :
    ∀ n : ℕ, 1 ≤ n → ∀ α β, (M ^ n) α β ≤ C / ((ℓ α) ^ 2 * m β) := by
  intro n hn α β
  have hMn : ∀ i j, 0 ≤ (M ^ n) i j := pow_nonneg_entries M hM n
  have hterm_le_vec : (M ^ n) α β * m β ≤ ((M ^ n).mulVec m) α := by
    rw [Matrix.mulVec, dotProduct]
    exact single_le_sum (fun j _ => mul_nonneg (hMn α j) (hm j).le) (mem_univ β)
  have hvec_nn : ∀ i, 0 ≤ ((M ^ n).mulVec m) i := fun i => by
    rw [Matrix.mulVec, dotProduct]
    exact sum_nonneg fun j _ => mul_nonneg (hMn i j) (hm j).le
  have hα_le_sum : (ℓ α) ^ 2 * ((M ^ n).mulVec m) α ≤ C :=
    le_trans
      (single_le_sum (fun i _ => mul_nonneg (sq_nonneg (ℓ i)) (hvec_nn i)) (mem_univ α))
      (hbound n hn)
  have hprod : (M ^ n) α β * ((ℓ α) ^ 2 * m β) ≤ C := by
    calc
      (M ^ n) α β * ((ℓ α) ^ 2 * m β)
          = (ℓ α) ^ 2 * ((M ^ n) α β * m β) := by ring
      _ ≤ (ℓ α) ^ 2 * ((M ^ n).mulVec m) α :=
          mul_le_mul_of_nonneg_left hterm_le_vec (sq_nonneg _)
      _ ≤ C := hα_le_sum
  exact (le_div_iff₀ (mul_pos (sq_pos_of_pos (hℓ α)) (hm β))).mpr hprod

/-- **Proposition 12.2 (`prop:ep-matrix`), part 2**:
Under the same hyperbolic-area bound on `M^n m`, no nonnegative nonzero eigenvector `M v = ρ v`
can have eigenvalue `ρ > 1` (i.e. the Perron spectral radius satisfies `ρ(M) ≤ 1`). -/
theorem ep_matrix_eig_le_one
    (M : Matrix ι ι ℝ) (m ℓ v : ι → ℝ) (ρ C : ℝ)
    (hM : ∀ α β, 0 ≤ M α β)
    (hm : ∀ β, 0 < m β)
    (hℓ : ∀ α, 0 < ℓ α)
    (hbound : ∀ n : ℕ, 1 ≤ n → ∑ α, (ℓ α) ^ 2 * ((M ^ n).mulVec m) α ≤ C)
    (hv_nonneg : ∀ α, 0 ≤ v α)
    (hv_ne : v ≠ 0)
    (heig : M.mulVec v = ρ • v) :
    ρ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨α0, hα0_ne⟩ : ∃ α0, v α0 ≠ 0 := Function.ne_iff.mp hv_ne
  have hα0_pos : 0 < v α0 := lt_of_le_of_ne (hv_nonneg α0) (Ne.symm hα0_ne)
  set B : ℝ := ∑ β, (C / ((ℓ α0) ^ 2 * m β)) * v β
  have hvec_bound : ∀ n : ℕ, 1 ≤ n → ρ ^ n * v α0 ≤ B := by
    intro n hn
    have hpow := congr_fun (pow_mulVec_of_mulVec_eq M v ρ heig n) α0
    simp only [Pi.smul_apply, smul_eq_mul] at hpow
    rw [← hpow, Matrix.mulVec, dotProduct]
    refine sum_le_sum fun β _ => ?_
    exact mul_le_mul_of_nonneg_right
      (ep_matrix_entries_bounded M m ℓ C hM hm hℓ hbound n hn α0 β)
      (hv_nonneg β)
  have hgrow : Tendsto (fun n : ℕ => ρ ^ n * v α0) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const hα0_pos
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp ((eventually_ge_atTop (1 : ℕ)).and (hgrow.eventually_gt_atTop B))
  obtain ⟨hn1, hnbig⟩ := hN N le_rfl
  have hle := hvec_bound N hn1
  linarith

end EpsteinMatrix

end Thurston.Core
