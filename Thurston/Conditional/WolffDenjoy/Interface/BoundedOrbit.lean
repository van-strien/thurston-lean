import Mathlib

/-!
# Step 1 of Lemma 2.1, proved against an interface

In the paper, `T` is Teichmüller space and `σ` is the Thurston pullback. Lean has no Teichmüller
space, so this file does not mention it. It lists the only two facts the argument uses:

* `T` is a proper metric space (closed bounded sets are compact);
* `σ` strictly decreases the distance between any two different points.

The theorem then holds for every space and map with these properties. Whether Teichmüller space
and the pullback have them is a separate claim, which the paper cites from the literature.
-/

namespace Thurston

/-- A strictly distance-decreasing self-map of a proper metric space that has one bounded orbit
has a fixed point. -/
theorem exists_fixed_point_of_bounded_orbit
    {T : Type*} [MetricSpace T] [ProperSpace T]
    (σ : T → T) (hσ : ∀ x y, x ≠ y → dist (σ x) (σ y) < dist x y)
    (o : T) (hbounded : Bornology.IsBounded (Set.range fun n : ℕ => σ^[n] o)) :
    ∃ y, σ y = y := by
  -- `σ` does not expand distances, so it is continuous.
  have hle : ∀ x y, dist (σ x) (σ y) ≤ dist x y := by
    intro x y
    by_cases h : x = y
    · subst h; simp
    · exact (hσ x y h).le
  have hcont : Continuous σ :=
    (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using hle)).continuous
  -- The closure of the orbit is compact, and `σ` maps it into itself.
  have hcompact : IsCompact (closure (Set.range fun n : ℕ => σ^[n] o)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure
  have hne : (closure (Set.range fun n : ℕ => σ^[n] o)).Nonempty :=
    ⟨o, subset_closure ⟨0, rfl⟩⟩
  have hmapsS : Set.MapsTo σ (Set.range fun n : ℕ => σ^[n] o) (Set.range fun n : ℕ => σ^[n] o) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, Function.iterate_succ_apply' σ n o⟩
  have hmaps := hmapsS.closure hcont
  -- The displacement `x ↦ dist x (σ x)` attains its minimum on that compact set, at `y`.
  have hf : Continuous fun x => dist x (σ x) := continuous_id.dist hcont
  obtain ⟨y, hy, hmin⟩ := hcompact.exists_isMinOn hne hf.continuousOn
  refine ⟨y, ?_⟩
  -- If `y` moved, `σ y` would have a smaller displacement, against minimality.
  by_contra hmoved
  have hlt : dist (σ y) (σ (σ y)) < dist y (σ y) := hσ y (σ y) (Ne.symm hmoved)
  have hge : dist y (σ y) ≤ dist (σ y) (σ (σ y)) := hmin (hmaps hy)
  exact absurd hlt (not_lt.mpr hge)

/-- Sanity check: the assumptions can hold. On the real line, halving satisfies them, and the
theorem returns its fixed point. An interface whose assumptions contradict each other would
prove anything, so each interface should come with a model like this one. -/
example : ∃ y : ℝ, y / 2 = y :=
  exists_fixed_point_of_bounded_orbit (fun x : ℝ => x / 2)
    (fun x y hxy => by
      have h : dist (x / 2) (y / 2) = dist x y / 2 := by
        rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div]; norm_num
      rw [h]; linarith [dist_pos.mpr hxy])
    0
    ((Set.finite_singleton (0 : ℝ)).isBounded.subset (by
      rintro _ ⟨n, rfl⟩
      simp [Function.iterate_fixed (f := fun x : ℝ => x / 2) (x := 0) (by norm_num) n]))

end Thurston

#print axioms Thurston.exists_fixed_point_of_bounded_orbit
