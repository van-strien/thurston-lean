import Mathlib
import Thurston.Conditional.WolffDenjoy.Interface.Section2

/-!
# Reducing the two "in paper" assumptions of the Section 2 interface

The interface in `Thurston/Conditional/WolffDenjoy/Interface/Section2.lean` assumes two facts
that the paper argues itself, inside step 2 of the proof of Lemma 2.1:

* `sum_compatible`: foliations with pairwise zero intersection can be added, and intersection
  with *every* foliation is additive on the sum;
* `finite_dim`: compatible foliations with linearly independent intersection functions come in
  bounded number.

This file checks the paper's arguments for both, from weaker and more classical inputs.

* `inter_eq_sum_of_simple`: additivity against simple classes gives additivity against every
  foliation ("additivity holds against weighted simple curves and extends to all of MF by
  continuity and density").
* `finite_dim_of_invariance_of_dimension`: the paper's finite-sum argument for the dimension
  bound. Its inputs are three classical facts:
  1. the topology of `MF` is the one given by intersection numbers with simple classes [FLP];
  2. `MF` is homeomorphic to `ℝ^N` (Hubbard–Masur; `N = 2(|A| - 2)` in the paper);
  3. invariance of dimension (Brouwer): an open nonempty subset of `ℝ^m` has no continuous
     injective map to `ℝ^N` unless `m ≤ N`. Mathlib does not have this theorem yet.
-/

open Filter Topology

namespace Thurston

open MeasuredFoliations

/-- Additivity of intersection numbers against simple classes extends to every measured
foliation, by homogeneity, density of weighted simple curves, and continuity. -/
theorem inter_eq_sum_of_simple {MF : Type*} [MetricSpace MF] [Zero MF] [SMul ℝ MF]
    [MeasuredFoliations MF] {m : ℕ} (F : Fin m → MF) (G : MF)
    (h : ∀ α ∈ (simple : Set MF), inter G α = ∑ i, inter (F i) α) :
    ∀ V : MF, inter G V = ∑ i, inter (F i) V := by
  have hc : ∀ U : MF, Continuous fun V : MF => inter U V := fun U =>
    inter_continuous.comp (continuous_const.prodMk continuous_id)
  have hclosed : IsClosed {V : MF | inter G V = ∑ i, inter (F i) V} :=
    isClosed_eq (hc G) (continuous_finsetSum _ fun i _ => hc (F i))
  have hsub : {V : MF | ∃ c : ℝ, 0 ≤ c ∧ ∃ α ∈ (simple : Set MF), V = c • α} ⊆
      {V : MF | inter G V = ∑ i, inter (F i) V} := by
    rintro V ⟨c, hc0, α, hα, rfl⟩
    have hs : ∀ U : MF, inter U (c • α) = c * inter U α := fun U => by
      rw [inter_comm, inter_smul c α U hc0, inter_comm]
    show inter G (c • α) = ∑ i, inter (F i) (c • α)
    simp only [hs, h α hα, Finset.mul_sum]
  exact fun V => hclosed.closure_subset_iff.2 hsub (simple_dense V)

/-- The dimension bound of step 2, by the paper's argument: "If `I_{F_1}, …, I_{F_m}` are
linearly independent, the map `(c_1, …, c_m) ↦ Σ c_ℓ F_ℓ` for `c_ℓ > 0` is continuous and
injective, by intersection additivity. […] Invariance of dimension therefore bounds `m`."

This statement does not use the class `MeasuredFoliations`, so it cannot use the assumption
`finite_dim` that it replaces. The sum of compatible foliations is only needed against simple
classes. -/
theorem finite_dim_of_invariance_of_dimension {MF : Type*} [TopologicalSpace MF] [SMul ℝ MF]
    (inter : MF → MF → ℝ) (simple : Set MF)
    (inter_comm : ∀ U V : MF, inter U V = inter V U)
    (inter_smul : ∀ (c : ℝ) (U V : MF), 0 ≤ c → inter (c • U) V = c * inter U V)
    (sum_compatible : ∀ (m : ℕ) (F : Fin m → MF), (∀ i j, inter (F i) (F j) = 0) →
      ∃ G : MF, ∀ α ∈ simple, inter G α = ∑ i, inter (F i) α)
    (hind : IsInducing fun U : MF => fun α : simple => inter U α)
    (N : ℕ) (e : MF ≃ₜ (Fin N → ℝ))
    (hinv : ∀ (m : ℕ) (U : Set (Fin m → ℝ)), IsOpen U → U.Nonempty →
      ∀ g : U → (Fin N → ℝ), Continuous g → Function.Injective g → m ≤ N) :
    ∀ (m : ℕ) (F : Fin m → MF), (∀ i j, inter (F i) (F j) = 0) →
      LinearIndependent ℝ (fun i : Fin m => fun α : simple => inter (F i) α) → m ≤ N := by
  intro m F hF hli
  -- The open set of positive coefficient vectors.
  have hUopen : IsOpen {c : Fin m → ℝ | ∀ ℓ, 0 < c ℓ} := by
    have hU : {c : Fin m → ℝ | ∀ ℓ, 0 < c ℓ} = ⋂ ℓ, {c : Fin m → ℝ | 0 < c ℓ} := by
      ext c; simp
    rw [hU]
    exact isOpen_iInter_of_finite fun ℓ => isOpen_lt continuous_const (continuous_apply ℓ)
  have hUne : ({c : Fin m → ℝ | ∀ ℓ, 0 < c ℓ}).Nonempty := ⟨fun _ => 1, fun _ => one_pos⟩
  -- For positive coefficients `c`, a foliation `Φ c` that plays the role of `Σ c_ℓ F_ℓ`.
  have hex : ∀ c : {c : Fin m → ℝ | ∀ ℓ, 0 < c ℓ}, ∃ G : MF, ∀ α ∈ simple,
      inter G α = ∑ ℓ, (c : Fin m → ℝ) ℓ * inter (F ℓ) α := by
    intro c
    have hcompat : ∀ i j,
        inter ((c : Fin m → ℝ) i • F i) ((c : Fin m → ℝ) j • F j) = 0 := by
      intro i j
      rw [inter_smul _ _ _ (c.2 i).le, inter_comm, inter_smul _ _ _ (c.2 j).le, inter_comm,
        hF i j, mul_zero, mul_zero]
    obtain ⟨G, hG⟩ := sum_compatible m (fun ℓ => (c : Fin m → ℝ) ℓ • F ℓ) hcompat
    refine ⟨G, fun α hα => ?_⟩
    rw [hG α hα]
    exact Finset.sum_congr rfl fun ℓ _ => inter_smul _ _ _ (c.2 ℓ).le
  choose Φ hΦ using hex
  -- It is continuous, because the topology is given by intersection with simple classes.
  have hcont : Continuous Φ := by
    rw [hind.continuous_iff]
    refine continuous_pi fun α => ?_
    have hfun : (fun c : {c : Fin m → ℝ | ∀ ℓ, 0 < c ℓ} => inter (Φ c) (α : MF)) =
        fun c : {c : Fin m → ℝ | ∀ ℓ, 0 < c ℓ} =>
          ∑ ℓ, (c : Fin m → ℝ) ℓ * inter (F ℓ) α := by
      funext c; exact hΦ c α α.2
    show Continuous fun c : {c : Fin m → ℝ | ∀ ℓ, 0 < c ℓ} => inter (Φ c) (α : MF)
    rw [hfun]
    exact continuous_finsetSum _ fun ℓ _ =>
      ((continuous_apply ℓ).comp continuous_subtype_val).mul continuous_const
  -- It is injective, because the intersection functions are linearly independent.
  have hinj : Function.Injective Φ := by
    intro c c' hcc
    have hzero : ∑ ℓ, ((c : Fin m → ℝ) ℓ - (c' : Fin m → ℝ) ℓ) •
        (fun α : simple => inter (F ℓ) α) = 0 := by
      funext α
      have h1 := hΦ c α α.2
      have h2 := hΦ c' α α.2
      rw [hcc] at h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
        Finset.sum_sub_distrib]
      rw [← h1, ← h2, sub_self]
    have hall := Fintype.linearIndependent_iff.1 hli _ hzero
    apply Subtype.ext
    funext ℓ
    exact sub_eq_zero.1 (hall ℓ)
  -- Invariance of dimension.
  exact hinv m _ hUopen hUne (fun c => e (Φ c)) (e.continuous.comp hcont)
    (e.injective.comp hinj)

end Thurston
