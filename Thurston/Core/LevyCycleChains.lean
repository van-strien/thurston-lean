import Mathlib

/-!
# Lemma 4.3 (`lem:chain`): Chains of lifts

Formalization of Lemma 4.3 (`lem:chain`) from S. van Strien,
*The Thurston algorithm for meromorphic and rational maps* (version 22, 3 December 2026).

Paper statement:
Let `α_0, α_1, …, α_K` be essential classes with pairwise zero intersection, such that each
`α_{j+1}` is the class of a closed component of degree `d_{j+1}` of the preimage under `f`
of a representative of `α_j`. If `d_{a+1} = … = d_{a+r} = 1` for some `a` with `a + r ≤ K`,
then `f` has a Levy cycle. In particular, if `f` has no Levy cycle and `K ≥ r * b`, then
`d_1 ⋯ d_K ≥ 2^b`.

Here the topological fact from `[FMar, Proposition 1.3, Corollary 1.9]` — that pairwise disjoint
essential curve classes belong to a finite set `S` of cardinality at most `r` — is stated as a
hypothesis `S.card ≤ r` and `∀ j ≤ K, α j ∈ S`. Both conclusions (existence of a minimal
degree-1 repeat / Levy cycle, and the exponential degree bound `2^b ≤ ∏ d_j`) are proved
directly in Lean 4 + Mathlib with no extra axioms.
-/

open Finset

namespace Thurston.Core

/-- A minimal repeat inside `[a, a + r]` along a sequence `α : ℕ → C` whose values on
`[a, a + r]` lie in a finite set `S` of size at most `r`: there exist `a ≤ i < i' ≤ a + r`
with `α i = α i'` and `α` pairwise distinct on `[i, i')`. -/
theorem exists_minimal_repeat {C : Type*}
    (α : ℕ → C) (S : Finset C) (a r : ℕ)
    (hcard : S.card ≤ r)
    (hmem : ∀ j ∈ Icc a (a + r), α j ∈ S) :
    ∃ i i', a ≤ i ∧ i < i' ∧ i' ≤ a + r ∧ α i = α i' ∧
      ∀ u v, i ≤ u → u < v → v < i' → α u ≠ α v := by
  classical
  have hrep : ∃ d : ℕ, 0 < d ∧ ∃ i, a ≤ i ∧ i + d ≤ a + r ∧ α i = α (i + d) := by
    have hlt : S.card < (Icc a (a + r)).card := by
      rw [Nat.card_Icc]
      omega
    obtain ⟨u, hu, v, hv, hne, heq⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to hlt hmem
    rw [mem_Icc] at hu hv
    rcases lt_or_gt_of_ne hne with huv | hvu
    · exact ⟨v - u, by omega, u, hu.1, by omega,
        by simpa [Nat.add_sub_cancel' huv.le] using heq⟩
    · exact ⟨u - v, by omega, v, hv.1, by omega,
        by simpa [Nat.add_sub_cancel' hvu.le] using heq.symm⟩
  let d := Nat.find hrep
  have hd_spec : 0 < d ∧ ∃ i, a ≤ i ∧ i + d ≤ a + r ∧ α i = α (i + d) := Nat.find_spec hrep
  obtain ⟨hd_pos, i, hi_ge, hid_le, hα_eq⟩ := hd_spec
  refine ⟨i, i + d, hi_ge, by omega, hid_le, hα_eq, ?_⟩
  intro u v hiu huv hv_lt heq_uv
  have hlt_d : v - u < d := by omega
  have hnot := Nat.find_min hrep hlt_d
  apply hnot
  refine ⟨by omega, u, by omega, by omega, ?_⟩
  simpa [Nat.add_sub_cancel' huv.le] using heq_uv

/-- First assertion of Lemma 4.3 (`lem:chain`): if a block of `r` consecutive steps
`d_{a+1} = … = d_{a+r} = 1` all have degree 1, then there is a minimal repeat `a ≤ i < i' ≤ a + r`
whose steps all have degree 1 (a Levy cycle when read in reverse order). -/
theorem chain_has_levy_cycle_of_deg_one_block {C : Type*}
    (α : ℕ → C) (d : ℕ → ℕ) (S : Finset C) (a r : ℕ)
    (hcard : S.card ≤ r)
    (hmem : ∀ j ∈ Icc a (a + r), α j ∈ S)
    (hdeg1 : ∀ j ∈ Icc (a + 1) (a + r), d j = 1) :
    ∃ i i', a ≤ i ∧ i < i' ∧ i' ≤ a + r ∧ α i = α i' ∧
      (∀ u v, i ≤ u → u < v → v < i' → α u ≠ α v) ∧
      (∀ j, i < j → j ≤ i' → d j = 1) := by
  obtain ⟨i, i', hi, hii', hi'le, heq, hdist⟩ :=
    exists_minimal_repeat α S a r hcard hmem
  refine ⟨i, i', hi, hii', hi'le, heq, hdist, ?_⟩
  intro j hij hji'
  exact hdeg1 j (mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Contrapositive on a single block of length `r`: if there is no degree-1 repeat inside
`[a, a + r]` and every degree is at least 1, then at least one step in `(a, a + r]` has
degree at least 2. -/
lemma exists_deg_ge_two_in_block {C : Type*}
    (α : ℕ → C) (d : ℕ → ℕ) (S : Finset C) (a r : ℕ)
    (hcard : S.card ≤ r)
    (hmem : ∀ j ∈ Icc a (a + r), α j ∈ S)
    (hpos : ∀ j ∈ Icc (a + 1) (a + r), 1 ≤ d j)
    (hnoLevy : ¬ ∃ i i', a ≤ i ∧ i < i' ∧ i' ≤ a + r ∧ α i = α i' ∧
      (∀ u v, i ≤ u → u < v → v < i' → α u ≠ α v) ∧
      (∀ j, i < j → j ≤ i' → d j = 1)) :
    ∃ j ∈ Icc (a + 1) (a + r), 2 ≤ d j := by
  by_contra h
  push Not at h
  have hdeg1 : ∀ j ∈ Icc (a + 1) (a + r), d j = 1 := by
    intro j hj
    have h1 := hpos j hj
    have h2 := h j hj
    omega
  exact hnoLevy (chain_has_levy_cycle_of_deg_one_block α d S a r hcard hmem hdeg1)

/-- The product of degrees over a single block `(a, a + r]` is at least `2` when every step has
degree `≥ 1` and at least one step has degree `≥ 2`. -/
private lemma two_le_prod_of_exists_two (d : ℕ → ℕ) (s : Finset ℕ)
    (hpos : ∀ j ∈ s, 1 ≤ d j) (htwo : ∃ j ∈ s, 2 ≤ d j) :
    2 ≤ ∏ j ∈ s, d j := by
  obtain ⟨j0, hj0, hdj0⟩ := htwo
  rw [← mul_prod_erase s d hj0]
  have hrest : 1 ≤ ∏ j ∈ s.erase j0, d j :=
    Finset.one_le_prod fun j hj => hpos j (mem_of_mem_erase hj)
  calc
    2 = 2 * 1 := (mul_one 2).symm
    _ ≤ d j0 * ∏ j ∈ s.erase j0, d j := Nat.mul_le_mul hdj0 hrest

/-- Second assertion of Lemma 4.3 (`lem:chain`): if the chain `α_0, …, α_K` has values in a
set `S` of size at most `r`, every step has degree `d_j ≥ 1`, there is no Levy cycle (no minimal
degree-1 repeat inside `[0, K]`), and `K ≥ r * b`, then `2^b ≤ ∏_{j=1}^K d_j`. -/
theorem chain_prod_deg_ge_two_pow {C : Type*}
    (α : ℕ → C) (d : ℕ → ℕ) (S : Finset C) (K r b : ℕ)
    (hcard : S.card ≤ r)
    (hmem : ∀ j ≤ K, α j ∈ S)
    (hpos : ∀ j ∈ Icc 1 K, 1 ≤ d j)
    (hnoLevy : ¬ ∃ i i', i < i' ∧ i' ≤ K ∧ α i = α i' ∧
      (∀ u v, i ≤ u → u < v → v < i' → α u ≠ α v) ∧
      (∀ j, i < j → j ≤ i' → d j = 1))
    (hK : r * b ≤ K) :
    2 ^ b ≤ ∏ j ∈ Icc 1 K, d j := by
  have hprefix : ∀ m, r * m ≤ K → 2 ^ m ≤ ∏ j ∈ Icc 1 (r * m), d j := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hrm : r * (m + 1) = r * m + r := by ring
      have hm_le : r * m ≤ K := by omega
      have hsplit : Icc 1 (r * (m + 1)) =
          Icc 1 (r * m) ∪ Icc (r * m + 1) (r * m + r) := by
        ext j
        simp only [mem_Icc, mem_union]
        omega
      have hdisj : Disjoint (Icc 1 (r * m)) (Icc (r * m + 1) (r * m + r)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [mem_Icc] at hj1 hj2
        omega
      rw [hsplit, prod_union hdisj, pow_succ]
      have hblock_two : 2 ≤ ∏ j ∈ Icc (r * m + 1) (r * m + r), d j := by
        apply two_le_prod_of_exists_two
        · intro j hj
          rw [mem_Icc] at hj
          exact hpos j (mem_Icc.mpr ⟨by omega, by omega⟩)
        · apply exists_deg_ge_two_in_block α d S (r * m) r hcard
          · intro j hj
            rw [mem_Icc] at hj
            exact hmem j (by omega)
          · intro j hj
            rw [mem_Icc] at hj
            exact hpos j (mem_Icc.mpr ⟨by omega, by omega⟩)
          · rintro ⟨i, i', _, hii', hi'le, heq, hdist, hdeg1⟩
            exact hnoLevy ⟨i, i', hii', by omega, heq, hdist, hdeg1⟩
      exact Nat.mul_le_mul (ih hm_le) hblock_two
  have hsub : Icc 1 (r * b) ⊆ Icc 1 K := Icc_subset_Icc_right hK
  have htail : ∏ j ∈ Icc 1 (r * b), d j ≤ ∏ j ∈ Icc 1 K, d j := by
    rw [← prod_sdiff hsub]
    have hrest : 1 ≤ ∏ j ∈ Icc 1 K \ Icc 1 (r * b), d j :=
      Finset.one_le_prod fun j hj => hpos j (mem_sdiff.mp hj).1
    calc
      ∏ j ∈ Icc 1 (r * b), d j
          = 1 * ∏ j ∈ Icc 1 (r * b), d j := (one_mul _).symm
      _ ≤ (∏ j ∈ Icc 1 K \ Icc 1 (r * b), d j) * ∏ j ∈ Icc 1 (r * b), d j :=
        Nat.mul_le_mul_right _ hrest
  exact le_trans (hprefix b hK) htail

end Thurston.Core
