import Thurston.Core.PerronObstructionBounds

/-!
# Lemma 4.2 (`lem:levy-obstruction`): Levy cycles give obstructions

Formalization of Lemma 4.2 from S. van Strien,
*The Thurston algorithm for meromorphic and rational maps* (version 22, 3 December 2026):

> **Lemma 4.2 (Levy cycles give obstructions):** For all three classes of maps, a Levy cycle
> generates a Thurston obstruction.

The proof decomposes into three self-contained pure-Mathlib components:

1. **Monotone stabilization (`levy_stable_multicurve_exists`)**:
   If `P : Finset C → Finset C` is monotone, `L ⊆ P L`, and `(P^[i] L).card ≤ r` for all `i`,
   then `i ↦ P^[i] L` is increasing and stabilizes at some `k ≤ r - L.card` with `L ⊆ P^[k] L`
   and `P (P^[k] L) = P^[k] L`.
2. **Cycle lower bound on matrix powers (`levy_cycle_pow_diag_ge_one`,
   `levy_cycle_trace_pow_ge_one`)**:
   If `M : Matrix Γ Γ ℝ` is entrywise nonnegative and has a period-`p` cycle with
   `M (γ i) (γ (i + 1)) ≥ 1`, then `(M ^ p) (γ i) (γ i) ≥ 1` for every `i < p`,
   `(M ^ (k * p)) (γ 0) (γ 0) ≥ 1`, and `Matrix.trace (M ^ (k * p)) ≥ 1` for all `k`.
3. **Spectral radius lower bound (`spectralRadius_ge_one_of_pow_diag_ge_one`,
   `levy_cycle_spectralRadius_ge_one`, `levy_obstruction`)**:
   Any entrywise nonnegative matrix `M` with `(M ^ p) γ γ ≥ 1` (`p ≥ 1`) satisfies
   `1 ≤ spectralRadius ℂ (M.map (algebraMap ℝ ℂ))`. Combining Parts 1–3 gives an `f`-stable
   multicurve `Γ^* ⊇ L` whose Thurston matrix has spectral radius at least `1`.
-/

open Finset Filter Topology Matrix

namespace Thurston.Core

/-! ## Part 1: Monotone stabilization of `P(Γ)` -/

section Stabilization

variable {C : Type*}

/-- If `P` is monotone and `L ⊆ P L`, then each iterate is contained in the next. -/
theorem levy_iterate_subset_succ (P : Finset C → Finset C)
    (hmono : ∀ Γ₁ Γ₂, Γ₁ ⊆ Γ₂ → P Γ₁ ⊆ P Γ₂)
    (L : Finset C) (hL : L ⊆ P L) :
    ∀ i : ℕ, P^[i] L ⊆ P^[i + 1] L
  | 0 => hL
  | i + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hmono _ _ (levy_iterate_subset_succ P hmono L hL i)

/-- The sequence `i ↦ P^[i] L` is monotone with respect to `⊆`. -/
theorem levy_iterate_mono (P : Finset C → Finset C)
    (hmono : ∀ Γ₁ Γ₂, Γ₁ ⊆ Γ₂ → P Γ₁ ⊆ P Γ₂)
    (L : Finset C) (hL : L ⊆ P L)
    {i j : ℕ} (hij : i ≤ j) :
    P^[i] L ⊆ P^[j] L := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi
    exact Subset.rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (levy_iterate_subset_succ P hmono L hL j)

/-- **Lemma 4.2, stabilization step**:
A monotone operator `P` on finite multicurves with `L ⊆ P L` and uniform cardinality bound
`(P^[i] L).card ≤ r` stabilizes in at most `r - L.card` steps at an `f`-stable multicurve
`Γ^* = P^[k] L ⊇ L`. -/
theorem levy_stable_multicurve_exists (P : Finset C → Finset C)
    (hmono : ∀ Γ₁ Γ₂, Γ₁ ⊆ Γ₂ → P Γ₁ ⊆ P Γ₂)
    (L : Finset C) (hL : L ⊆ P L) (r : ℕ)
    (hcard : ∀ i : ℕ, (P^[i] L).card ≤ r) :
    ∃ k ≤ r - L.card, L ⊆ P^[k] L ∧ P (P^[k] L) = P^[k] L ∧ (P^[k] L).card ≤ r := by
  by_contra hno
  push Not at hno
  have hne : ∀ k ≤ r - L.card, P (P^[k] L) ≠ P^[k] L := by
    intro k hk heq
    have hgt := hno k hk (levy_iterate_mono P hmono L hL (Nat.zero_le k)) heq
    have hle := hcard k
    omega
  have hgrow : ∀ j ≤ r - L.card + 1, L.card + j ≤ (P^[j] L).card := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj_le : j ≤ r - L.card := Nat.lt_succ_iff.mp hj
      have hsub : P^[j] L ⊆ P^[j + 1] L := levy_iterate_subset_succ P hmono L hL j
      have hneq : P^[j] L ≠ P^[j + 1] L := by
        rw [Function.iterate_succ_apply']
        exact (hne j hj_le).symm
      have hlt : (P^[j] L).card < (P^[j + 1] L).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩)
      have := ih (Nat.le_succ_of_le hj_le)
      omega
  have hL_le : L.card ≤ r := by simpa using hcard 0
  have h1 := hgrow (r - L.card + 1) le_rfl
  have h2 := hcard (r - L.card + 1)
  omega

end Stabilization

/-! ## Part 2: Cycle lower bound on matrix powers -/

section CyclePowers

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Along a chain of entries `≥ 1` in a nonnegative matrix `M`, the corresponding entry of `M^m`
is at least `1`. -/
theorem levy_chain_pow_ge_one (M : Matrix Γ Γ ℝ) (hM : ∀ α β, 0 ≤ M α β)
    (p : ℕ) (γ : ℕ → Γ) (hstep : ∀ i < p, 1 ≤ M (γ i) (γ (i + 1))) :
    ∀ a m : ℕ, a + m ≤ p → 1 ≤ (M ^ m) (γ a) (γ (a + m))
  | a, 0, _ => by simp
  | a, m + 1, h => by
    have hm : a + m < p := by omega
    have ih : 1 ≤ (M ^ m) (γ a) (γ (a + m)) :=
      levy_chain_pow_ge_one M hM p γ hstep a m (by omega)
    have hnext : 1 ≤ M (γ (a + m)) (γ (a + m + 1)) := hstep (a + m) hm
    rw [pow_succ, Matrix.mul_apply]
    have hterm :
        (M ^ m) (γ a) (γ (a + m)) * M (γ (a + m)) (γ (a + (m + 1))) ≤
          ∑ β, (M ^ m) (γ a) β * M β (γ (a + (m + 1))) :=
      single_le_sum
        (fun β _ => mul_nonneg (pow_nonneg_entries M hM m (γ a) β) (hM β _))
        (mem_univ (γ (a + m)))
    have hmul : (1 : ℝ) ≤ (M ^ m) (γ a) (γ (a + m)) * M (γ (a + m)) (γ (a + (m + 1))) := by
      have : a + (m + 1) = a + m + 1 := by omega
      rw [this]
      nlinarith
    exact le_trans hmul hterm

/-- Along a period-`p` Levy cycle (`M (γ i) (γ (i + 1)) ≥ 1` with `γ p = γ 0`), every diagonal
entry `(M ^ p) (γ i) (γ i)` for `i < p` is at least `1`. -/
theorem levy_cycle_pow_diag_ge_one (M : Matrix Γ Γ ℝ) (hM : ∀ α β, 0 ≤ M α β)
    (p : ℕ) (γ : ℕ → Γ) (hper : γ p = γ 0)
    (hstep : ∀ i < p, 1 ≤ M (γ i) (γ (i + 1))) :
    ∀ i < p, 1 ≤ (M ^ p) (γ i) (γ i) := by
  intro i hi
  have h1 : 1 ≤ (M ^ (p - i)) (γ i) (γ 0) := by
    have := levy_chain_pow_ge_one M hM p γ hstep i (p - i) (by omega)
    rwa [Nat.add_sub_of_le hi.le, hper] at this
  have h2 : 1 ≤ (M ^ i) (γ 0) (γ i) := by
    simpa using levy_chain_pow_ge_one M hM p γ hstep 0 i (by omega)
  have hsplit : M ^ p = M ^ (p - i) * M ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi.le]
  rw [hsplit, Matrix.mul_apply]
  have hterm :
      (M ^ (p - i)) (γ i) (γ 0) * (M ^ i) (γ 0) (γ i) ≤
        ∑ β, (M ^ (p - i)) (γ i) β * (M ^ i) β (γ i) :=
    single_le_sum
      (fun β _ => mul_nonneg
        (pow_nonneg_entries M hM (p - i) (γ i) β)
        (pow_nonneg_entries M hM i β (γ i)))
      (mem_univ (γ 0))
  nlinarith

/-- If `(M ^ p) α α ≥ 1` for a nonnegative matrix `M`, then `(M ^ (k * p)) α α ≥ 1`
for every `k : ℕ`. -/
theorem pow_mul_diag_ge_one (M : Matrix Γ Γ ℝ) (hM : ∀ α β, 0 ≤ M α β)
    (p : ℕ) (α : Γ) (hdiag : 1 ≤ (M ^ p) α α) :
    ∀ k : ℕ, 1 ≤ (M ^ (k * p)) α α
  | 0 => by simp
  | k + 1 => by
    have ih := pow_mul_diag_ge_one M hM p α hdiag k
    have hsplit : M ^ ((k + 1) * p) = M ^ (k * p) * M ^ p := by
      rw [Nat.add_mul, one_mul, pow_add]
    rw [hsplit, Matrix.mul_apply]
    have hterm :
        (M ^ (k * p)) α α * (M ^ p) α α ≤ ∑ β, (M ^ (k * p)) α β * (M ^ p) β α :=
      single_le_sum
        (fun β _ =>
          mul_nonneg (pow_nonneg_entries M hM (k * p) α β) (pow_nonneg_entries M hM p β α))
        (mem_univ α)
    nlinarith

/-- If `(M ^ p) α α ≥ 1` for a nonnegative matrix `M`, then `trace (M ^ (k * p)) ≥ 1` for all
`k`. -/
theorem trace_pow_mul_ge_one (M : Matrix Γ Γ ℝ) (hM : ∀ α β, 0 ≤ M α β)
    (p : ℕ) (α : Γ) (hdiag : 1 ≤ (M ^ p) α α) (k : ℕ) :
    1 ≤ Matrix.trace (M ^ (k * p)) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  have hsingle : (M ^ (k * p)) α α ≤ ∑ β, (M ^ (k * p)) β β :=
    single_le_sum (fun β _ => pow_nonneg_entries M hM (k * p) β β) (mem_univ α)
  exact le_trans (pow_mul_diag_ge_one M hM p α hdiag k) hsingle

/-- Along a period-`p` Levy cycle (`p ≥ 1`), `trace (M ^ (k * p)) ≥ 1` for every `k : ℕ`. -/
theorem levy_cycle_trace_pow_ge_one (M : Matrix Γ Γ ℝ) (hM : ∀ α β, 0 ≤ M α β)
    (p : ℕ) (hp : 1 ≤ p) (γ : ℕ → Γ) (hper : γ p = γ 0)
    (hstep : ∀ i < p, 1 ≤ M (γ i) (γ (i + 1))) (k : ℕ) :
    1 ≤ Matrix.trace (M ^ (k * p)) :=
  trace_pow_mul_ge_one M hM p (γ 0)
    (levy_cycle_pow_diag_ge_one M hM p γ hper hstep 0 (by omega)) k

end CyclePowers

/-! ## Part 3: Spectral radius `ρ(M) ≥ 1` and combined Lemma 4.2 -/

section SpectralRadius

variable {Γ : Type*} [Fintype Γ]

private lemma norm_multiset_sum_le_card_mul (s : Multiset ℂ) (b : ℝ)
    (hb : ∀ z ∈ s, ‖z‖ ≤ b) : ‖s.sum‖ ≤ (s.card : ℝ) * b := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have hx : ‖x‖ ≤ b := hb x (Multiset.mem_cons_self x s)
    have hs : ‖s.sum‖ ≤ (s.card : ℝ) * b :=
      ih fun z hz => hb z (Multiset.mem_cons_of_mem hz)
    calc
      ‖x + s.sum‖ ≤ ‖x‖ + ‖s.sum‖ := norm_add_le x s.sum
      _ ≤ b + (s.card : ℝ) * b := add_le_add hx hs
      _ = ((s.card : ℝ) + 1) * b := by ring

/-- If an entrywise nonnegative real matrix `M` satisfies `(M ^ p) γ γ ≥ 1` for some `p ≥ 1`
and `γ : Γ`, then its complex spectral radius satisfies `1 ≤ spectralRadius ℂ (M.map _)`. -/
theorem spectralRadius_ge_one_of_pow_diag_ge_one [DecidableEq Γ]
    (M : Matrix Γ Γ ℝ) (hM : ∀ α β, 0 ≤ M α β)
    (p : ℕ) (hp : 1 ≤ p) (γ : Γ) (hdiag : 1 ≤ (M ^ p) γ γ) :
    1 ≤ spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) := by
  set A : Matrix Γ Γ ℂ := M.map (algebraMap ℝ ℂ)
  by_contra hlt
  push Not at hlt
  have hne_top : spectralRadius ℂ A ≠ ⊤ := ne_top_of_lt hlt
  set r : ℝ := (spectralRadius ℂ A).toReal
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hr1 : r < 1 := by
    have h := (ENNReal.toReal_lt_toReal hne_top ENNReal.one_ne_top).mpr hlt
    simpa [r] using h
  have htrace_bound : ∀ k : ℕ, 1 ≤ (Fintype.card Γ : ℝ) * (r ^ p) ^ (k + 1) := by
    intro k
    set m : ℕ := (k + 1) * p
    have hm_pos : 0 < m := Nat.mul_pos (Nat.succ_pos k) (by omega)
    have hpow_map : A ^ m = (M ^ m).map (algebraMap ℝ ℂ) := by
      simpa [A, RingHom.mapMatrix_apply] using
        (map_pow (RingHom.mapMatrix (algebraMap ℝ ℂ)) M m).symm
    have htr_eq : (A ^ m).trace = ((M ^ m).trace : ℂ) := by
      rw [hpow_map, Matrix.trace, Matrix.trace]
      simp [Matrix.diag_apply]
    have htr_ge : (1 : ℝ) ≤ (M ^ m).trace := trace_pow_mul_ge_one M hM p γ hdiag (k + 1)
    have hnorm_ge : (1 : ℝ) ≤ ‖(A ^ m).trace‖ := by
      rw [htr_eq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact htr_ge
    have hroot_le : ∀ μ ∈ (A ^ m).charpoly.roots, ‖μ‖ ≤ r ^ m := by
      intro μ hμ
      have hisroot : (A ^ m).charpoly.IsRoot μ := Polynomial.isRoot_of_mem_roots hμ
      have hspec : μ ∈ spectrum ℂ (A ^ m) :=
        Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hisroot
      rw [spectrum.map_pow_of_pos A hm_pos] at hspec
      obtain ⟨lam, hlam, rfl⟩ := hspec
      have hlam_enn : (‖lam‖₊ : ENNReal) ≤ spectralRadius ℂ A := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun x (_ : x ∈ spectrum ℂ A) => (‖x‖₊ : ENNReal)) lam hlam
      have hlam_le : ‖lam‖ ≤ r := by
        have h := ENNReal.toReal_mono hne_top hlam_enn
        simpa [r] using h
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg lam) hlam_le m
    have htr_roots : (A ^ m).trace = (A ^ m).charpoly.roots.sum :=
      Matrix.trace_eq_sum_roots_charpoly (A ^ m)
    have hcard_le : ((A ^ m).charpoly.roots.card : ℝ) ≤ (Fintype.card Γ : ℝ) := by
      have h1 : (A ^ m).charpoly.roots.card ≤ (A ^ m).charpoly.natDegree :=
        Polynomial.card_roots' _
      have h2 : (A ^ m).charpoly.natDegree = Fintype.card Γ :=
        Matrix.charpoly_natDegree_eq_dim (A ^ m)
      exact_mod_cast (h2 ▸ h1)
    have hnorm_le : ‖(A ^ m).trace‖ ≤ (Fintype.card Γ : ℝ) * r ^ m := by
      rw [htr_roots]
      exact le_trans (norm_multiset_sum_le_card_mul _ (r ^ m) hroot_le)
        (mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hr0 m))
    have hpow_eq : r ^ m = (r ^ p) ^ (k + 1) := by
      simp [m, mul_comm, pow_mul]
    rw [← hpow_eq]
    exact le_trans hnorm_ge hnorm_le
  have hrp0 : 0 ≤ r ^ p := pow_nonneg hr0 p
  have hrp1 : r ^ p < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hlim :
      Tendsto (fun k : ℕ => (Fintype.card Γ : ℝ) * (r ^ p) ^ (k + 1)) atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun k : ℕ => (r ^ p) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hrp0 hrp1).comp (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.mul hpow_lim
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall htrace_bound)
  linarith

/-- A nonnegative matrix containing a period-`p` Levy cycle (`p ≥ 1`) has spectral radius at
least `1`. -/
theorem levy_cycle_spectralRadius_ge_one
    (M : Matrix Γ Γ ℝ) (hM : ∀ α β, 0 ≤ M α β)
    (p : ℕ) (hp : 1 ≤ p) (γ : ℕ → Γ) (hper : γ p = γ 0)
    (hstep : ∀ i < p, 1 ≤ M (γ i) (γ (i + 1))) :
    1 ≤ spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) := by
  classical
  exact spectralRadius_ge_one_of_pow_diag_ge_one M hM p hp (γ 0)
    (levy_cycle_pow_diag_ge_one M hM p γ hper hstep 0 (by omega))

/-- **Lemma 4.2 (`lem:levy-obstruction`, combined)**:
Given a monotone pullback operator `P` on finite multicurves with `L ⊆ P L` and uniform bound
`(P^[i] L).card ≤ r`, together with a family of nonnegative Thurston matrices `M Γ` whose
entries along the period-`p` Levy cycle in `L` are `≥ 1` on any `f`-stable `Γ ⊇ L`,
there exists an `f`-stable multicurve `Γ^* ⊇ L` with `Γ^*.card ≤ r` and
`1 ≤ spectralRadius ℂ ((M Γ^*).map (algebraMap ℝ ℂ))`. -/
theorem levy_obstruction {C : Type*}
    (P : Finset C → Finset C)
    (hmono : ∀ Γ₁ Γ₂, Γ₁ ⊆ Γ₂ → P Γ₁ ⊆ P Γ₂)
    (L : Finset C) (hL : L ⊆ P L) (r : ℕ)
    (hcard : ∀ i : ℕ, (P^[i] L).card ≤ r)
    (M : ∀ Γ : Finset C, Matrix Γ Γ ℝ)
    (hM_nonneg : ∀ (Γ : Finset C), L ⊆ Γ → P Γ = Γ → ∀ α β : Γ, 0 ≤ M Γ α β)
    (p : ℕ) (hp : 1 ≤ p) (γ : ℕ → C) (hper : γ p = γ 0)
    (hγ_mem : ∀ i < p, γ i ∈ L)
    (hM_cycle : ∀ (Γ : Finset C), L ⊆ Γ → P Γ = Γ →
      ∀ i < p, ∀ (h1 : γ i ∈ Γ) (h2 : γ (i + 1) ∈ Γ),
        1 ≤ M Γ ⟨γ i, h1⟩ ⟨γ (i + 1), h2⟩) :
    ∃ Γ_star : Finset C,
      L ⊆ Γ_star ∧
      P Γ_star = Γ_star ∧
      Γ_star.card ≤ r ∧
      1 ≤ spectralRadius ℂ ((M Γ_star).map (algebraMap ℝ ℂ)) := by
  obtain ⟨k, _, hLΓ, hfix, hΓcard⟩ := levy_stable_multicurve_exists P hmono L hL r hcard
  set Γ_star : Finset C := P^[k] L
  have hmem_mod : ∀ i : ℕ, γ (i % p) ∈ Γ_star :=
    fun i => hLΓ (hγ_mem (i % p) (Nat.mod_lt i (by omega)))
  let γ' : ℕ → Γ_star := fun i => ⟨γ (i % p), hmem_mod i⟩
  have hper' : γ' p = γ' 0 := by
    apply Subtype.ext
    simp [γ']
  have hstep' : ∀ i < p, 1 ≤ M Γ_star (γ' i) (γ' (i + 1)) := by
    intro i hi
    have h1 : γ (i % p) = γ i := by rw [Nat.mod_eq_of_lt hi]
    have h2 : γ ((i + 1) % p) = γ (i + 1) := by
      rcases Nat.lt_or_eq_of_le (by omega : i + 1 ≤ p) with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt]
      · rw [heq, Nat.mod_self, hper]
    have hmem1 : γ i ∈ Γ_star := hLΓ (hγ_mem i hi)
    have hmem2 : γ (i + 1) ∈ Γ_star := by
      rcases Nat.lt_or_eq_of_le (by omega : i + 1 ≤ p) with hlt | heq
      · exact hLΓ (hγ_mem (i + 1) hlt)
      · rw [heq, hper]
        exact hLΓ (hγ_mem 0 (by omega))
    have hcycle := hM_cycle Γ_star hLΓ hfix i hi hmem1 hmem2
    have hγi : γ' i = ⟨γ i, hmem1⟩ := Subtype.ext h1
    have hγi1 : γ' (i + 1) = ⟨γ (i + 1), hmem2⟩ := Subtype.ext h2
    rw [hγi, hγi1]
    exact hcycle
  exact ⟨Γ_star, hLΓ, hfix, hΓcard,
    levy_cycle_spectralRadius_ge_one (M Γ_star)
      (hM_nonneg Γ_star hLΓ hfix) p hp γ' hper' hstep'⟩

/-- Sanity check: the 2-cycle permutation matrix has spectral radius at least `1`. -/
example : 1 ≤ spectralRadius ℂ ((!![(0 : ℝ), 1; 1, 0]).map (algebraMap ℝ ℂ)) := by
  refine levy_cycle_spectralRadius_ge_one (!![(0 : ℝ), 1; 1, 0]) ?_ 2 (by omega)
    (fun i => if i % 2 = 0 then (0 : Fin 2) else 1) (by decide) ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i hi
    interval_cases i <;> norm_num

end SpectralRadius

end Thurston.Core
