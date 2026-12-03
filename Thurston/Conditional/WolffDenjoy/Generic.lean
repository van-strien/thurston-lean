import Mathlib

/-!
# Two general facts used in the proof of Lemma 2.1

Neither mentions Teichmüller theory. Both are proved from Mathlib alone.
-/

open Filter Topology

namespace Thurston

/-- Selection of a subsequence along which countably many sequences of sets converge.
All sets `A i k` lie in one compact set. Along `ψ`, for every `k`, a point that is a limit of
points of the sets `A (ψ (θ m)) k` along a further subsequence `θ` is already a limit of points of
the sets `A (ψ m) k` along `ψ` itself.

This replaces the paper's "compactness of the Hausdorff space of nonempty compact subsets and a
diagonal extraction". -/
theorem exists_kuratowski_subseq {X : Type*} [MetricSpace X] {ℬ : Set X} (hℬ : IsCompact ℬ)
    (A : ℕ → ℕ → Set X) (hA : ∀ i k, A i k ⊆ ℬ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (k : ℕ) (U : X) (θ : ℕ → ℕ) (V : ℕ → X), StrictMono θ →
      (∀ m, V m ∈ A (ψ (θ m)) k) → Tendsto V atTop (𝓝 U) →
      ∃ W : ℕ → X, (∀ᶠ m in atTop, W m ∈ A (ψ m) k) ∧ Tendsto W atTop (𝓝 U) := by
  classical
  -- A countable set `D` whose closure contains `ℬ`.
  obtain ⟨D, hDc, hD⟩ := hℬ.isSeparable
  have : Countable ↥D := hDc.to_subtype
  -- For each ball `B(d, 1/(n+1))` with `d ∈ D`, and each `k`: does `A i k` meet the ball?
  let f : ℕ → (↥D × ℕ × ℕ → Bool) := fun i j =>
    decide (∃ a ∈ A i j.2.2, dist a (j.1 : X) < 1 / ((j.2.1 : ℝ) + 1))
  -- Along a subsequence `ψ` every one of these yes/no sequences is eventually constant.
  obtain ⟨g, ψ, hψ, hlim⟩ := CompactSpace.tendsto_subseq f
  have hconst : ∀ j, ∀ᶠ m in atTop, f (ψ m) j = g j := by
    intro j
    have hj : Tendsto (fun m => f (ψ m) j) atTop (𝓝 (g j)) := tendsto_pi_nhds.1 hlim j
    exact hj.eventually ((isOpen_discrete ({g j} : Set Bool)).mem_nhds rfl)
  refine ⟨ψ, hψ, fun k U θ V hθ hV hlimV => ?_⟩
  have hUℬ : U ∈ ℬ :=
    hℬ.isClosed.mem_of_tendsto hlimV (Eventually.of_forall fun m => hA _ _ (hV m))
  -- Key claim: along `ψ` itself the sets `A (ψ m) k` come arbitrarily close to `U`.
  have hclaim : ∀ ε > 0, ∀ᶠ m in atTop, ∃ a ∈ A (ψ m) k, dist a U < ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    have hrpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨d, hdD, hd⟩ := Metric.mem_closure_iff.1 (hD hUℬ) (1 / ((n : ℝ) + 1) / 2) (half_pos hrpos)
    have hV' : ∀ᶠ m in atTop, f (ψ (θ m)) (⟨d, hdD⟩, n, k) = true := by
      have hnear : ∀ᶠ m in atTop, dist (V m) U < 1 / ((n : ℝ) + 1) / 2 :=
        (Metric.tendsto_nhds.1 hlimV) _ (half_pos hrpos)
      filter_upwards [hnear] with m hm
      simp only [f, decide_eq_true_eq]
      refine ⟨V m, hV m, ?_⟩
      calc dist (V m) d ≤ dist (V m) U + dist U d := dist_triangle _ _ _
        _ < 1 / ((n : ℝ) + 1) / 2 + 1 / ((n : ℝ) + 1) / 2 := add_lt_add hm hd
        _ = 1 / ((n : ℝ) + 1) := add_halves _
    have hg : g (⟨d, hdD⟩, n, k) = true := by
      obtain ⟨m, hm1, hm2⟩ :=
        ((hθ.tendsto_atTop.eventually (hconst (⟨d, hdD⟩, n, k))).and hV').exists
      rw [← hm1, hm2]
    filter_upwards [hconst (⟨d, hdD⟩, n, k)] with m hm
    rw [hg] at hm
    simp only [f, decide_eq_true_eq] at hm
    obtain ⟨a, ha, had⟩ := hm
    refine ⟨a, ha, ?_⟩
    have hdU : dist d U < 1 / ((n : ℝ) + 1) / 2 := by rw [dist_comm]; exact hd
    calc dist a U ≤ dist a d + dist d U := dist_triangle _ _ _
      _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) / 2 := add_lt_add had hdU
      _ < ε := by linarith
  -- Choose points of `A (ψ m) k` that nearly realise the distance to `U`.
  have hex : ∀ m : ℕ, ∃ w : X, (A (ψ m) k).Nonempty →
      w ∈ A (ψ m) k ∧ dist U w < Metric.infDist U (A (ψ m) k) + 1 / ((m : ℝ) + 1) := by
    intro m
    by_cases hne : (A (ψ m) k).Nonempty
    · have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      obtain ⟨w, hw, hdw⟩ := (Metric.infDist_lt_iff hne).1
        (lt_add_of_pos_right (Metric.infDist U (A (ψ m) k)) hpos)
      exact ⟨w, fun _ => ⟨hw, hdw⟩⟩
    · exact ⟨U, fun h => absurd h hne⟩
  choose W hW using hex
  have hne : ∀ᶠ m in atTop, (A (ψ m) k).Nonempty :=
    (hclaim 1 one_pos).mono fun m ⟨a, ha, _⟩ => ⟨a, ha⟩
  refine ⟨W, hne.mono fun m hm => (hW m hm).1, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) < ε / 2 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hclaim (ε / 2) (half_pos hε)).and h1)
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨⟨a, ha, hda⟩, hm1⟩ := hN m hm
  have hinf : Metric.infDist U (A (ψ m) k) ≤ dist U a := Metric.infDist_le_dist_of_mem ha
  have hWm := (hW m ⟨a, ha⟩).2
  rw [dist_comm] at hda
  rw [dist_comm]
  linarith

/-- Finitely many linearly independent real functions on a set `ι`: the coefficients of a linear
combination are bounded by the values of the combination at finitely many test points.

This replaces the paper's invertible matrix `J = (i(F_ℓ, β_j))`. -/
theorem exists_finset_coeff_bound {ι : Type*} {b : ℕ} (v : Fin b → ι → ℝ)
    (hv : LinearIndependent ℝ v) :
    ∃ (S : Finset ι) (A : ℝ), 0 ≤ A ∧ ∀ (c : Fin b → ℝ) (ℓ : Fin b),
      |c ℓ| ≤ A * ∑ α ∈ S, |∑ j, c j * v j α| := by
  classical
  -- The row of values at the point `α`.
  let r : ι → (Fin b → ℝ) := fun α j => v j α
  -- The rows span `ℝ^b`. A functional that vanishes on every row is a linear relation among
  -- the `v j`, so it is zero.
  have hspan : Submodule.span ℝ (Set.range r) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have hrow : ∀ α, f (r α) = 0 := fun α =>
      LinearMap.mem_ker.1 (hf (Submodule.subset_span ⟨α, rfl⟩))
    have hfx : ∀ x : Fin b → ℝ, f x = ∑ j, x j * f (Pi.single j 1) := by
      intro x
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsingle : (Pi.single j (x j) : Fin b → ℝ) = x j • Pi.single j 1 := by
        ext i; simp [Pi.single_apply]
      rw [hsingle, map_smul, smul_eq_mul]
    have hcomb : ∑ j, f (Pi.single j 1) • v j = 0 := by
      funext α
      have h := hrow α
      rw [hfx] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hzero : ∀ j, f (Pi.single j 1) = 0 := Fintype.linearIndependent_iff.1 hv _ hcomb
    exact hf0 (LinearMap.ext fun x => by rw [hfx]; simp [hzero])
  -- Each basis vector is a finite combination of rows.
  have hw : ∀ ℓ : Fin b, ∃ w : ι →₀ ℝ, (w.sum fun α a => a • r α) = Pi.single ℓ 1 := by
    intro ℓ
    have hmem : (Pi.single ℓ 1 : Fin b → ℝ) ∈ Submodule.span ℝ (Set.range r) := by
      rw [hspan]; exact Submodule.mem_top
    exact Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
  choose w hw using hw
  -- The test points are the points used by these combinations.
  refine ⟨Finset.univ.biUnion fun ℓ => (w ℓ).support,
    ∑ ℓ, ∑ α ∈ Finset.univ.biUnion fun ℓ' => (w ℓ').support, |w ℓ α|,
    Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun α _ => abs_nonneg _, ?_⟩
  intro c ℓ
  set S := Finset.univ.biUnion fun ℓ' => (w ℓ').support with hS
  have hsub : (w ℓ).support ⊆ S :=
    Finset.subset_biUnion_of_mem (fun ℓ' => (w ℓ').support) (Finset.mem_univ ℓ)
  have h1 : ∀ j : Fin b, ∑ α ∈ S, w ℓ α * v j α = (Pi.single ℓ 1 : Fin b → ℝ) j := by
    intro j
    rw [← hw ℓ, Finsupp.sum, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, r]
    exact (Finset.sum_subset hsub fun α _ hα => by
      simp [Finsupp.notMem_support_iff.1 hα]).symm
  have hrepr : c ℓ = ∑ α ∈ S, w ℓ α * ∑ j, c j * v j α := by
    calc c ℓ = ∑ j, c j * (Pi.single ℓ 1 : Fin b → ℝ) j := by simp [Pi.single_apply]
      _ = ∑ j, c j * ∑ α ∈ S, w ℓ α * v j α := by simp only [h1]
      _ = ∑ α ∈ S, w ℓ α * ∑ j, c j * v j α := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring
  calc |c ℓ| = |∑ α ∈ S, w ℓ α * ∑ j, c j * v j α| := congrArg _ hrepr
    _ ≤ ∑ α ∈ S, |w ℓ α * ∑ j, c j * v j α| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ α ∈ S, |w ℓ α| * |∑ j, c j * v j α| := by simp only [abs_mul]
    _ ≤ ∑ α ∈ S, (∑ ℓ', ∑ β ∈ S, |w ℓ' β|) * |∑ j, c j * v j α| := by
        refine Finset.sum_le_sum fun α hα => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc |w ℓ α| ≤ ∑ β ∈ S, |w ℓ β| :=
              Finset.single_le_sum (f := fun β => |w ℓ β|) (fun β _ => abs_nonneg _) hα
          _ ≤ ∑ ℓ', ∑ β ∈ S, |w ℓ' β| :=
              Finset.single_le_sum (f := fun ℓ' => ∑ β ∈ S, |w ℓ' β|)
                (fun ℓ' _ => Finset.sum_nonneg fun β _ => abs_nonneg _) (Finset.mem_univ ℓ)
    _ = (∑ ℓ', ∑ β ∈ S, |w ℓ' β|) * ∑ α ∈ S, |∑ j, c j * v j α| := (Finset.mul_sum _ _ _).symm

end Thurston
