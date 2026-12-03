import Mathlib

/-!
# Lemma 7.8 (`cor:poles`, Pole bookkeeping) & Lemma 2.5 (`lem:saturation`, Saturation counting)

Formalization of the Riemann–Hurwitz pole-counting inequalities used twice in S. van Strien,
*The Thurston algorithm for meromorphic and rational maps* (version 22, 3 December 2026):

1. **Lemma 7.8 (`cor:poles`)**: Given a degree-`d` branched covering `R` over a pole set `P_v` of
   size `m ≥ 4`, with preimage set `E = R⁻¹(P_v)` and local degrees `deg z ≥ 1` summing to `d * m`
   and total ramification `ϱ = ∑_{z ∈ E} (deg z - 1) ≤ 2 * d - 2`, let `P_w = {z ∈ E | deg z = 1}`
   be the unramified preimages. Then:
   - `|P_w| ≥ d * m - 2 * ϱ ≥ d * (m - 4) + 4 ≥ m`;
   - if `|P_w| = m` and `d ≥ 2`, then `m = 4`, `ϱ = 2 * d - 2` (every critical value of `R` lies
     in `P_v`), and every ramified point in `E` is simple (`deg z = 2`).

2. **Lemma 2.5 (`lem:saturation`)**:
   - **Orbifold rigidity**: If `P ⊆ Y`, `|P| = 4`, degree `D ≥ 2`, every unramified preimage of
     `Y` lies in `Y`, and total ramification `ϱ ≤ 2 * D - 2`, then `Y = P`, `ϱ = 2 * D - 2`,
     every ramified point over `Y` is simple (`deg z = 2`), and the unramified preimages of `P`
     are exactly `P` — leaving orbifold Euler characteristic `2 - |P_f|/2 ≥ 0` (non-hyperbolic).
   - **Uniform bound `N₀`**: Over a finite set `A`, if every 4-element subset `P ⊆ A` is
     eventually unsaturated and saturation is downward-monotone in `m`, then there is a uniform
     `N₀` above which no 4-element subset is `m`-saturated.
-/

open Finset

namespace Thurston.Core

section PoleBookkeeping

variable {α : Type*}

/-- Exact fiber-count identity: `#E + ∑_{z ∈ E} (deg z - 1) = ∑_{z ∈ E} deg z`. -/
lemma card_add_ramification_eq_sum_deg (E : Finset α) (deg : α → ℕ)
    (hpos : ∀ z ∈ E, 1 ≤ deg z) :
    E.card + ∑ z ∈ E, (deg z - 1) = ∑ z ∈ E, deg z := by
  have h1 : E.card = ∑ _z ∈ E, (1 : ℕ) := by simp
  rw [h1, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have := hpos z hz
  omega

/-- Each ramified point (`deg z ≥ 2`) contributes at least `1` to `ϱ = ∑ (deg z - 1)`, so
the number of ramified preimages is at most `ϱ`. -/
lemma card_ramified_le_ramification (E : Finset α) (deg : α → ℕ) :
    (E.filter fun z => 2 ≤ deg z).card ≤ ∑ z ∈ E, (deg z - 1) := by
  calc
    (E.filter fun z => 2 ≤ deg z).card
        = ∑ _z ∈ E.filter (fun z => 2 ≤ deg z), (1 : ℕ) := by simp
    _ ≤ ∑ z ∈ E.filter (fun z => 2 ≤ deg z), (deg z - 1) := by
        refine sum_le_sum fun z hz => ?_
        have h2 : 2 ≤ deg z := (mem_filter.mp hz).2
        omega
    _ ≤ ∑ z ∈ E, (deg z - 1) :=
        sum_le_sum_of_subset (filter_subset _ E)

/-- Partition of `E` into unramified (`deg z = 1`) and ramified (`deg z ≥ 2`) points. -/
lemma card_unramified_add_ramified (E : Finset α) (deg : α → ℕ)
    (hpos : ∀ z ∈ E, 1 ≤ deg z) :
    (E.filter fun z => deg z = 1).card + (E.filter fun z => 2 ≤ deg z).card = E.card := by
  classical
  have hdisj : Disjoint (E.filter fun z => deg z = 1) (E.filter fun z => 2 ≤ deg z) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    have a := (mem_filter.mp h1).2
    have b := (mem_filter.mp h2).2
    omega
  rw [← card_union_of_disjoint hdisj]
  congr 1
  ext z
  simp only [mem_union, mem_filter]
  constructor
  · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  · intro hz
    have h1 := hpos z hz
    rcases eq_or_lt_of_le h1 with h | h
    · exact Or.inl ⟨hz, h.symm⟩
    · exact Or.inr ⟨hz, h⟩

/-- Equality in `card_ramified_le_ramification` forces every ramified point in `E` to be simple
(`deg z = 2`). -/
lemma all_ramified_simple_of_card_eq_ramification (E : Finset α) (deg : α → ℕ)
    (heq : (E.filter fun z => 2 ≤ deg z).card = ∑ z ∈ E, (deg z - 1)) :
    ∀ z ∈ E, 2 ≤ deg z → deg z = 2 := by
  have hsum_eq :
      ∑ z ∈ E.filter (fun z => 2 ≤ deg z), (deg z - 1) = ∑ z ∈ E, (deg z - 1) := by
    refine sum_subset (filter_subset _ E) fun z hz hnot => ?_
    simp only [mem_filter, not_and, not_le] at hnot
    have := hnot hz
    omega
  have hcard_sum :
      ∑ z ∈ E.filter (fun z => 2 ≤ deg z), (1 : ℕ) =
        ∑ z ∈ E.filter (fun z => 2 ≤ deg z), (deg z - 1) := by
    simpa [hsum_eq] using heq
  have hle : ∀ z ∈ E.filter (fun z => 2 ≤ deg z), 1 ≤ deg z - 1 := by
    intro z hz
    have h2 : 2 ≤ deg z := (mem_filter.mp hz).2
    omega
  have hall := (sum_eq_sum_iff_of_le hle).mp hcard_sum
  intro z hz h2
  have hz' : z ∈ E.filter (fun z => 2 ≤ deg z) := mem_filter.mpr ⟨hz, h2⟩
  have := hall z hz'
  omega

/-- **Lemma 7.8(ii) (`cor:poles`)**: lower bound on the number of unramified preimages
`P_w = {z ∈ E | deg z = 1}`. -/
theorem cor_poles_lower_bound (E : Finset α) (deg : α → ℕ) (d m : ℕ)
    (hpos : ∀ z ∈ E, 1 ≤ deg z)
    (hsum : ∑ z ∈ E, deg z = d * m)
    (hrh : ∑ z ∈ E, (deg z - 1) ≤ 2 * d - 2)
    (hd : 1 ≤ d) (hm : 4 ≤ m) :
    m ≤ d * (m - 4) + 4 ∧
      d * (m - 4) + 4 ≤ (E.filter fun z => deg z = 1).card := by
  set ϱ := ∑ z ∈ E, (deg z - 1)
  have hcard_sum : E.card + ϱ = d * m := by
    simpa [ϱ, hsum] using card_add_ramification_eq_sum_deg E deg hpos
  have hram_le : (E.filter fun z => 2 ≤ deg z).card ≤ ϱ :=
    card_ramified_le_ramification E deg
  have hpart := card_unramified_add_ramified E deg hpos
  have hmul : d * (m - 4) + 4 * d = d * m := by
    calc
      d * (m - 4) + 4 * d = d * (m - 4) + d * 4 := by ring
      _ = d * (m - 4 + 4) := (Nat.mul_add d (m - 4) 4).symm
      _ = d * m := by rw [Nat.sub_add_cancel hm]
  have hstep1 : m ≤ d * (m - 4) + 4 := by
    have : 1 * (m - 4) ≤ d * (m - 4) := Nat.mul_le_mul_right (m - 4) hd
    omega
  have hstep2 : d * (m - 4) + 4 ≤ (E.filter fun z => deg z = 1).card := by
    omega
  exact ⟨hstep1, hstep2⟩

/-- **Lemma 7.8(iii) (`cor:poles`)**: equality `|P_w| = m` with `d ≥ 2` forces `m = 4`,
full ramification `ϱ = 2 * d - 2` (so every critical value lies in `P_v`), and every ramified
preimage in `E` to be simple (`deg z = 2`). -/
theorem cor_poles_equality_rigidity (E : Finset α) (deg : α → ℕ) (d m : ℕ)
    (hpos : ∀ z ∈ E, 1 ≤ deg z)
    (hsum : ∑ z ∈ E, deg z = d * m)
    (hrh : ∑ z ∈ E, (deg z - 1) ≤ 2 * d - 2)
    (hd : 2 ≤ d) (hm : 4 ≤ m)
    (heq : (E.filter fun z => deg z = 1).card = m) :
    m = 4 ∧
      ∑ z ∈ E, (deg z - 1) = 2 * d - 2 ∧
      ∀ z ∈ E, 2 ≤ deg z → deg z = 2 := by
  set ϱ := ∑ z ∈ E, (deg z - 1)
  have hcard_sum : E.card + ϱ = d * m := by
    simpa [ϱ, hsum] using card_add_ramification_eq_sum_deg E deg hpos
  have hram_le : (E.filter fun z => 2 ≤ deg z).card ≤ ϱ :=
    card_ramified_le_ramification E deg
  have hpart := card_unramified_add_ramified E deg hpos
  have hmul : d * (m - 4) + 4 * d = d * m := by
    calc
      d * (m - 4) + 4 * d = d * (m - 4) + d * 4 := by ring
      _ = d * (m - 4 + 4) := (Nat.mul_add d (m - 4) 4).symm
      _ = d * m := by rw [Nat.sub_add_cancel hm]
  have hm4 : m = 4 := by
    have hdm4 : d * (m - 4) + 4 ≤ m := by omega
    have h2m4 : 2 * (m - 4) ≤ d * (m - 4) := Nat.mul_le_mul_right (m - 4) hd
    omega
  have hϱ_eq : ϱ = 2 * d - 2 := by
    subst hm4
    omega
  have hram_eq : (E.filter fun z => 2 ≤ deg z).card = ϱ := by
    subst hm4
    omega
  have hsimple := all_ramified_simple_of_card_eq_ramification E deg hram_eq
  exact ⟨hm4, hϱ_eq, hsimple⟩

end PoleBookkeeping

section Saturation

variable {α : Type*}

/-- **Lemma 2.5 (`lem:saturation`), core counting contradiction**:
Suppose `P ⊆ Y`, `|P| = 4`, `D ≥ 2`, `E` is the preimage set `f⁻¹(Y)` with local degrees summing
to `D * |Y|`, total ramification `ϱ = ∑_{z ∈ E} (deg z - 1) ≤ 2 * D - 2`, and every unramified
point of `E` lies back in `Y` (saturation of `Y`). Then:
1. `Y = P` (so `|Y| = 4`),
2. `ϱ = 2 * D - 2` (every critical point of `f` lies in `f⁻¹(P)`),
3. every ramified point in `E` is simple (`deg z = 2`), and
4. the unramified preimages of `P` are *exactly* `P`. -/
theorem lem_saturation_counting (P Y E : Finset α) (deg : α → ℕ) (D : ℕ)
    (hPY : P ⊆ Y) (hP4 : P.card = 4) (hD : 2 ≤ D)
    (hpos : ∀ z ∈ E, 1 ≤ deg z)
    (hsum : ∑ z ∈ E, deg z = D * Y.card)
    (hrh : ∑ z ∈ E, (deg z - 1) ≤ 2 * D - 2)
    (hunram_sub : (E.filter fun z => deg z = 1) ⊆ Y) :
    Y = P ∧
      ∑ z ∈ E, (deg z - 1) = 2 * D - 2 ∧
      (∀ z ∈ E, 2 ≤ deg z → deg z = 2) ∧
      (E.filter fun z => deg z = 1) = P := by
  have hm4 : 4 ≤ Y.card := by
    rw [← hP4]
    exact card_le_card hPY
  have hlb := cor_poles_lower_bound E deg D Y.card hpos hsum hrh (by omega) hm4
  have hub : (E.filter fun z => deg z = 1).card ≤ Y.card := card_le_card hunram_sub
  have hcard_eq : (E.filter fun z => deg z = 1).card = Y.card :=
    le_antisymm hub (le_trans hlb.1 hlb.2)
  obtain ⟨hY4, hϱ, hsimple⟩ :=
    cor_poles_equality_rigidity E deg D Y.card hpos hsum hrh hD hm4 hcard_eq
  have hYP : Y = P := (eq_of_subset_of_card_le hPY (by omega)).symm
  have hUP : (E.filter fun z => deg z = 1) = P := by
    have hUY : (E.filter fun z => deg z = 1) = Y :=
      eq_of_subset_of_card_le hunram_sub (by omega)
    exact hUY.trans hYP
  exact ⟨hYP, hϱ, hsimple, hUP⟩

/-- Orbifold Euler characteristic inequality from `|P_f| ≤ 4`: if `ν = 2` on `P_f` and `1`
elsewhere, then `χ = 2 - |P_f| / 2 ≥ 0` (the orbifold is not hyperbolic). -/
lemma orbifold_euler_nonneg {Pf : Finset α} (hPf : Pf.card ≤ 4) :
    (0 : ℝ) ≤ 2 - (Pf.card : ℝ) / 2 := by
  have h : (Pf.card : ℝ) ≤ 4 := by exact_mod_cast hPf
  linarith

/-- **Lemma 2.5 (`lem:saturation`), uniform `N₀` step**:
Given a finite set `A` and a downward-monotone predicate `Sat P m` on 4-element subsets
`P ⊆ A`, if every 4-element subset fails `Sat P m` for some finite `m`, then there is a
uniform `N₀` such that no 4-element subset satisfies `Sat P m` for any `m ≥ N₀`. -/
theorem lem_saturation_uniform_bound (A : Finset α) (Sat : Finset α → ℕ → Prop)
    (hmono : ∀ P m' m, m' ≤ m → Sat P m → Sat P m')
    (hfin : ∀ P ∈ A.powersetCard 4, ∃ m, ¬ Sat P m) :
    ∃ N₀ : ℕ, ∀ P ∈ A.powersetCard 4, ∀ m ≥ N₀, ¬ Sat P m := by
  classical
  let mOf : Finset α → ℕ := fun P =>
    if h : P ∈ A.powersetCard 4 then Classical.choose (hfin P h) else 0
  refine ⟨(A.powersetCard 4).sup mOf, ?_⟩
  intro P hP m hm hSat
  have hmOf_le : mOf P ≤ (A.powersetCard 4).sup mOf := Finset.le_sup (f := mOf) hP
  have hSat_mOf : Sat P (mOf P) := hmono P (mOf P) m (le_trans hmOf_le hm) hSat
  have hnot : ¬ Sat P (mOf P) := by
    dsimp only [mOf]
    split_ifs
    exact Classical.choose_spec (hfin P hP)
  exact hnot hSat_mOf

end Saturation

end Thurston.Core
