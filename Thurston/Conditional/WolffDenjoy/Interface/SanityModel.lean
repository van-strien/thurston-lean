/-
A concrete consistency model of the Section 2 interface.

Why it is here: `lemma_2_1` is proved from the assumptions in
`Thurston/Conditional/WolffDenjoy/Interface/Section2.lean`.
If those assumptions contradicted each other, that proof would say nothing. This file gives one
example in which all of them hold, with `T` nonempty, so they are consistent.

What it does not show: the model is small (`T` is one point), so the map `σ` always has a fixed
point there and Lemma 2.1 is vacuous in it. It rules out a contradiction among the assumptions.
It does not show that they describe the real Teichmüller space.
-/
import Mathlib
import Thurston.Conditional.WolffDenjoy.Interface.Section2
open Filter Topology

namespace Thurston

/-! A model of the Section 2 interface. It shows that the assumptions of the two classes do not
contradict each other when `T` is nonempty.

`T` is a single point. `MF` is the plane `ℝ × ℝ` with its usual scalar multiplication,
`i(U, V) = |U.1 * V.2 - U.2 * V.1|` and `Ext U = U.1 ^ 2 + U.2 ^ 2`. Every element counts as a
simple class. -/

/-- If two vectors have zero intersection number and the first is nonzero, the second is a
multiple of the first. -/
lemma prop_of_inter_zero (U V : ℝ × ℝ) (hU : U ≠ 0)
    (h : |U.1 * V.2 - U.2 * V.1| = 0) : ∃ t : ℝ, V = t • U := by
  rw [abs_eq_zero] at h
  by_cases h1 : U.1 = 0
  · have h2 : U.2 ≠ 0 := by intro hh; exact hU (Prod.ext h1 hh)
    have hv1 : V.1 = 0 := by
      have hh : U.2 * V.1 = 0 := by have := h; rw [h1] at this; linarith
      exact (mul_eq_zero.mp hh).resolve_left h2
    refine ⟨V.2 / U.2, ?_⟩
    ext
    · simp only [Prod.smul_fst, smul_eq_mul, hv1, h1, mul_zero]
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_cancel₀ _ h2]
  · refine ⟨V.1 / U.1, ?_⟩
    ext
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
    · have hh : U.1 * V.2 = U.2 * V.1 := by linarith [h]
      simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h1]
      linarith [hh]

/-- The intersection number of a multiple of `W` with `V` is `|t|` times that of `W` with `V`. -/
lemma inter_smul_abs (t : ℝ) (W V : ℝ × ℝ) :
    |(t • W).1 * V.2 - (t • W).2 * V.1| = |t| * |W.1 * V.2 - W.2 * V.1| := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show t * W.1 * V.2 - t * W.2 * V.1 = t * (W.1 * V.2 - W.2 * V.1) by ring, abs_mul]

/-- `(x ^ 2 + y ^ 2 = 0) ↔ (x, y) = 0`. -/
lemma sq_add_sq_eq_zero_iff (V : ℝ × ℝ) : V.1 ^ 2 + V.2 ^ 2 = 0 ↔ V = 0 := by
  constructor
  · intro h
    have h1 : V.1 = 0 := by nlinarith [sq_nonneg V.1, sq_nonneg V.2]
    have h2 : V.2 = 0 := by nlinarith [sq_nonneg V.1, sq_nonneg V.2]
    exact Prod.ext h1 h2
  · intro h; rw [h]; norm_num

/-- A vector is nonzero iff its squared norm is positive. -/
lemma ne_zero_iff_sq_pos (V : ℝ × ℝ) : V ≠ 0 ↔ 0 < V.1 ^ 2 + V.2 ^ 2 := by
  constructor
  · intro hV
    rcases eq_or_ne V.1 0 with h1 | h1
    · have h2 : V.2 ≠ 0 := by intro h2; exact hV (Prod.ext h1 h2)
      nlinarith [sq_nonneg V.1, sq_pos_of_ne_zero h2]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg V.2]
  · intro h hV; rw [hV] at h; norm_num at h

/-- Lagrange's identity gives the Cauchy–Schwarz inequality for the determinant pairing. -/
lemma abs_cross_le (U V : ℝ × ℝ) :
    |U.1 * V.2 - U.2 * V.1| ≤ Real.sqrt (U.1 ^ 2 + U.2 ^ 2) * Real.sqrt (V.1 ^ 2 + V.2 ^ 2) := by
  rw [show Real.sqrt (U.1 ^ 2 + U.2 ^ 2) * Real.sqrt (V.1 ^ 2 + V.2 ^ 2)
      = Real.sqrt ((U.1 ^ 2 + U.2 ^ 2) * (V.1 ^ 2 + V.2 ^ 2)) from
        (Real.sqrt_mul (by positivity) _).symm]
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (U.1 * V.2 - U.2 * V.1), sq_nonneg (U.1 * V.1 + U.2 * V.2)]

noncomputable instance sanityMF : MeasuredFoliations (ℝ × ℝ) where
  inter U V := |U.1 * V.2 - U.2 * V.1|
  simple := Set.univ
  one_smul := by intro U; simp
  mul_smul := by intro c d U _ _; simp [smul_smul]
  zero_smul := by intro U; simp
  smul_continuous := by fun_prop
  inter_nonneg := by intro U V; exact abs_nonneg _
  inter_comm := by
    intro U V
    rw [show U.1 * V.2 - U.2 * V.1 = -(V.1 * U.2 - V.2 * U.1) by ring, abs_neg]
  inter_smul := by
    intro c U V hc
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show c * U.1 * V.2 - c * U.2 * V.1 = c * (U.1 * V.2 - U.2 * V.1) by ring, abs_mul,
      abs_of_nonneg hc]
  inter_continuous := by fun_prop
  simple_dense := by
    rw [show {V : ℝ × ℝ | ∃ c : ℝ, 0 ≤ c ∧ ∃ α ∈ (Set.univ : Set (ℝ × ℝ)), V = c • α}
        = Set.univ by
      ext V
      constructor
      · intro _; trivial
      · intro _
        exact ⟨1, zero_le_one, V, trivial, by simp⟩]
    exact dense_univ
  sum_compatible := by
    intro m F h
    by_cases hzero : ∃ i, F i ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      have hmult : ∀ i, ∃ t : ℝ, F i = t • F i₀ := fun i =>
        prop_of_inter_zero _ _ hi₀ (by
          have hh := h i i₀
          rw [show (F i₀).1 * (F i).2 - (F i₀).2 * (F i).1
                = -((F i).1 * (F i₀).2 - (F i).2 * (F i₀).1) by ring, abs_neg]
          exact hh)
      choose t ht using hmult
      refine ⟨(∑ j : Fin m, |t j|) • F i₀, ?_⟩
      intro V
      have key : ∀ i, |(F i).1 * V.2 - (F i).2 * V.1| =
          |t i| * |(F i₀).1 * V.2 - (F i₀).2 * V.1| := by
        intro i; rw [ht i]; exact inter_smul_abs _ _ _
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
      rw [show (∑ j, |t j|) * (F i₀).1 * V.2 - (∑ j, |t j|) * (F i₀).2 * V.1
            = (∑ j, |t j|) * ((F i₀).1 * V.2 - (F i₀).2 * V.1) by ring, abs_mul,
          abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)), Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => (key i).symm)
    · push Not at hzero
      refine ⟨0, ?_⟩
      intro V
      have hz : ∀ i, |(F i).1 * V.2 - (F i).2 * V.1| = 0 := by
        intro i; rw [hzero i]; simp
      simp only [hz, Finset.sum_const_zero]
      rw [show ((0 : ℝ × ℝ)).1 = 0 from rfl, show ((0 : ℝ × ℝ)).2 = 0 from rfl]
      simp
  finite_dim := by
    refine ⟨1, fun m F h hli => ?_⟩
    classical
    set f : Fin m → (↥(Set.univ : Set (ℝ × ℝ)) → ℝ) :=
      fun i α => |(F i).1 * (α : ℝ × ℝ).2 - (F i).2 * (α : ℝ × ℝ).1|
    have hfli : LinearIndependent ℝ f := hli
    have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range f)) = m := by
      rw [finrank_span_eq_card hfli]
      simp
    rcases Nat.eq_zero_or_pos m with hm | hm
    · omega
    · have hmem : ∀ i, f i ∈ Submodule.span ℝ {f ⟨0, hm⟩} := by
        intro i
        rcases eq_or_ne i ⟨0, hm⟩ with rfl | hne
        · exact Submodule.mem_span_singleton_self _
        · have hzero : F ⟨0, hm⟩ ≠ 0 := by
            intro hc
            have : f ⟨0, hm⟩ = 0 := by funext α; simp [f, hc]
            exact hfli.ne_zero ⟨0, hm⟩ this
          obtain ⟨t, ht⟩ := prop_of_inter_zero _ _ hzero (by
            have hh := h i ⟨0, hm⟩
            rw [show (F ⟨0, hm⟩).1 * (F i).2 - (F ⟨0, hm⟩).2 * (F i).1
                  = -((F i).1 * (F ⟨0, hm⟩).2 - (F i).2 * (F ⟨0, hm⟩).1) by ring, abs_neg]
            exact hh)
          rw [Submodule.mem_span_singleton]
          refine ⟨|t|, ?_⟩
          funext α
          simp only [Pi.smul_apply, smul_eq_mul, f, ht]
          exact (inter_smul_abs t (F ⟨0, hm⟩) (α : ℝ × ℝ)).symm
      have hsub : Submodule.span ℝ (Set.range f) ≤ Submodule.span ℝ {f ⟨0, hm⟩} := by
        rw [Submodule.span_le]
        rintro x ⟨i, rfl⟩
        exact hmem i
      calc m = Module.finrank ℝ (Submodule.span ℝ (Set.range f)) := hdim.symm
        _ ≤ Module.finrank ℝ (Submodule.span ℝ {f ⟨0, hm⟩}) := Submodule.finrank_mono hsub
        _ ≤ 1 := by
            rcases eq_or_ne (f ⟨0, hm⟩) 0 with h0 | h0
            · have : ℝ ∙ (f ⟨0, hm⟩) = ⊥ := by rw [h0, Submodule.span_singleton_eq_bot]
              rw [this, finrank_bot]; norm_num
            · rw [finrank_span_singleton h0]

noncomputable instance sanityExt : ExtremalLength Unit (ℝ × ℝ) where
  ext _ U := U.1 ^ 2 + U.2 ^ 2
  ext_nonneg := by intro x U; positivity
  ext_eq_zero := by intro x U; exact sq_add_sq_eq_zero_iff U
  ext_smul := by
    intro x c U _
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  ext_continuous := by intro x; fun_prop
  unitBall_compact := by
    intro x
    have hsub : {U : ℝ × ℝ | U.1 ^ 2 + U.2 ^ 2 ≤ 1} ⊆ Metric.closedBall 0 1 := by
      intro U hU
      have hU' : U.1 ^ 2 + U.2 ^ 2 ≤ 1 := hU
      simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
      rw [max_le_iff]
      constructor <;>
        nlinarith [sq_nonneg U.1, sq_nonneg U.2, abs_nonneg U.1, abs_nonneg U.2,
          sq_abs U.1, sq_abs U.2]
    exact (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) hsub
  minsky := by
    intro x U V
    rw [show MeasuredFoliations.inter U V = |U.1 * V.2 - U.2 * V.1| from rfl, sq_abs]
    nlinarith [sq_nonneg (U.1 * V.2 - U.2 * V.1), sq_nonneg (U.1 * V.1 + U.2 * V.2)]
  duality := by
    intro x U hU
    have hUpos : 0 < Real.sqrt (U.1 ^ 2 + U.2 ^ 2) := Real.sqrt_pos.mpr ((ne_zero_iff_sq_pos U).mp hU)
    constructor
    · rintro b ⟨V, hV, rfl⟩
      have hVpos : 0 < Real.sqrt (V.1 ^ 2 + V.2 ^ 2) :=
        Real.sqrt_pos.mpr ((ne_zero_iff_sq_pos V).mp hV)
      rw [div_le_iff₀ hVpos]
      exact abs_cross_le U V
    · intro b hb
      have hV0 : (⟨-U.2, U.1⟩ : ℝ × ℝ) ≠ 0 := by
        rw [ne_zero_iff_sq_pos]
        show 0 < (-U.2) ^ 2 + U.1 ^ 2
        nlinarith [sq_nonneg U.1, sq_nonneg U.2, (ne_zero_iff_sq_pos U).mp hU]
      have hval : |U.1 * (⟨-U.2, U.1⟩ : ℝ × ℝ).2 - U.2 * (⟨-U.2, U.1⟩ : ℝ × ℝ).1|
          / Real.sqrt ((⟨-U.2, U.1⟩ : ℝ × ℝ).1 ^ 2 + (⟨-U.2, U.1⟩ : ℝ × ℝ).2 ^ 2)
          = Real.sqrt (U.1 ^ 2 + U.2 ^ 2) := by
        show |U.1 * U.1 - U.2 * (-U.2)| / Real.sqrt ((-U.2) ^ 2 + U.1 ^ 2) = _
        have h1 : U.1 * U.1 - U.2 * (-U.2) = U.1 ^ 2 + U.2 ^ 2 := by ring
        have h2 : (-U.2) ^ 2 + U.1 ^ 2 = U.1 ^ 2 + U.2 ^ 2 := by ring
        rw [h1, h2, abs_of_nonneg (by positivity : (0 : ℝ) ≤ U.1 ^ 2 + U.2 ^ 2),
          div_eq_iff (ne_of_gt hUpos), ← sq,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ U.1 ^ 2 + U.2 ^ 2)]
      have := hb ⟨⟨-U.2, U.1⟩, hV0, hval.symm⟩
      exact this
  kerckhoff_le := by intro x y U; simp
  kerckhoff_max := by
    intro x y
    refine ⟨⟨1, 0⟩, ?_, ?_⟩
    · intro h; exact one_ne_zero (congrArg Prod.fst h)
    · simp

end Thurston
