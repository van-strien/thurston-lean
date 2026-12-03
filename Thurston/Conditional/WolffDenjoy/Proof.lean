import Mathlib
import Thurston.Conditional.WolffDenjoy.Interface.Section2
import Thurston.Conditional.WolffDenjoy.Interface.Lemma21
import Thurston.Conditional.WolffDenjoy.Interface.Theorem21
import Thurston.Conditional.WolffDenjoy.Interface.BoundedOrbit
import Thurston.Conditional.WolffDenjoy.Generic
import Thurston.Conditional.WolffDenjoy.Solved.RecordTimes
import Thurston.Conditional.WolffDenjoy.Solved.OrbitDistLe
import Thurston.Conditional.WolffDenjoy.Solved.DistortionLower
import Thurston.Conditional.WolffDenjoy.Solved.ExtLeOfInterLe
import Thurston.Conditional.WolffDenjoy.Solved.SqrtExtSumLe
import Thurston.Conditional.WolffDenjoy.Solved.InterLeOfSimple
import Thurston.Conditional.WolffDenjoy.Solved.InterEqZeroOfShort

/-!
# Lemma 2.1: the proof, from the Section 2 interface

The proof follows the paper's three steps. Each `theorem` below is one part. The last one,
`lemma_2_1`, derives the lemma from the parts.

Differences from the paper's text:

* The limit sets `K_k` are defined through sequences, not through the Hausdorff distance. `K_k`
  is the set of limits of sequences `W m ∈ K_{ψ m, k}`, and the subsequence `ψ` is chosen so that
  limits along further subsequences are already in `K_k` (`Selected`).
* The comparison of maxima in step 3 is used as an inequality between elements
  (`exists_mem_limitSet_ext_le`), not as an identity between maxima.
* Only the second inclusion of (2.4) is needed, and only it is proved.
* `T` is assumed nonempty.
-/

open Filter Topology

namespace Thurston

open MeasuredFoliations ExtremalLength

/-! ## The objects of the proof -/

variable {T MF : Type*} [MetricSpace T] [ProperSpace T] [MetricSpace MF] [Zero MF] [SMul ℝ MF]
  [MeasuredFoliations MF] [ExtremalLength T MF]

/-- `I_U`: intersection with `U`, as a function on the simple classes. -/
def interFun (U : MF) : ↥(simple (MF := MF)) → ℝ := fun α => inter U (α : MF)

/-- Step 1 data: `σ` does not expand distances, and `φ` lists record times of the orbit of `o`.
In the paper `x_j = σ^j o`, `n_i = φ i` and `R_i = d(o, x_{n_i})`. -/
structure Records (σ : T → T) (o : T) (φ : ℕ → ℕ) : Prop where
  nonexp : ∀ x y, dist (σ x) (σ y) ≤ dist x y
  mono : StrictMono φ
  toInfty : Tendsto (fun i => dist o (σ^[φ i] o)) atTop atTop
  record : ∀ i j, j ≤ φ i → dist o (σ^[j] o) ≤ dist o (σ^[φ i] o)

/-- The set `K_{i,k} = {U : Ext_{x_{n_i - k}} U ≤ e^{-2 R_i}}` of the paper. -/
def shortSet (σ : T → T) (o : T) (φ : ℕ → ℕ) (i k : ℕ) : Set MF :=
  {U | ext (σ^[φ i - k] o) U ≤ Real.exp (-(2 * dist o (σ^[φ i] o)))}

/-- The set `K_k` of the paper, along the subsequence `ψ`: the limits of sequences `W m` with
`W m` in `K_{ψ m, k}`. -/
def limitSet (σ : T → T) (o : T) (φ ψ : ℕ → ℕ) (k : ℕ) : Set MF :=
  {U | ∃ W : ℕ → MF, (∀ᶠ m in atTop, W m ∈ shortSet σ o φ (ψ m) k) ∧ Tendsto W atTop (𝓝 U)}

variable (MF) in
/-- The subsequence `ψ` is the one chosen in step 1: for each `k` the sets `K_{ψ m, k}` converge.
In the form used here: a limit along a further subsequence already belongs to `K_k`. -/
structure Selected (σ : T → T) (o : T) (φ ψ : ℕ → ℕ) : Prop where
  mono : StrictMono ψ
  upper : ∀ (k : ℕ) (U : MF) (θ : ℕ → ℕ) (V : ℕ → MF), StrictMono θ →
    (∀ m, V m ∈ shortSet σ o φ (ψ (θ m)) k) → Tendsto V atTop (𝓝 U) → U ∈ limitSet σ o φ ψ k

variable {σ : T → T} {o : T} {φ ψ : ℕ → ℕ}

/-! ## Step 1: record times and limit sets -/

/-- Every `K_{i,k}` lies in the unit ball `ℬ = {U : Ext_o U ≤ 1}` (distortion and the record
property). -/
theorem shortSet_subset_unitBall (h : Records σ o φ) (i k : ℕ) :
    (shortSet σ o φ i k : Set MF) ⊆ {U | ext o U ≤ 1} := by
  intro U hU
  simp only [shortSet, Set.mem_ofPred_eq] at hU ⊢
  have hrec : dist o (σ^[φ i - k] o) ≤ dist o (σ^[φ i] o) := h.record i (φ i - k) (Nat.sub_le _ _)
  calc ext o U ≤ Real.exp (2 * dist (σ^[φ i - k] o) o) * ext (σ^[φ i - k] o) U :=
        kerckhoff_le _ _ _
    _ ≤ Real.exp (2 * dist o (σ^[φ i] o)) * Real.exp (-(2 * dist o (σ^[φ i] o))) := by
        refine mul_le_mul (Real.exp_le_exp.2 ?_) hU (ext_nonneg _ _) (Real.exp_pos _).le
        rw [dist_comm]; linarith
    _ = 1 := by rw [← Real.exp_add]; simp

/-- The diagonal extraction of step 1. -/
theorem exists_selected (h : Records σ o φ) : ∃ ψ : ℕ → ℕ, Selected MF σ o φ ψ := by
  obtain ⟨ψ, hψ, hup⟩ := exists_kuratowski_subseq (unitBall_compact (MF := MF) o)
    (fun i k => (shortSet σ o φ i k : Set MF)) (fun i k => shortSet_subset_unitBall h i k)
  exact ⟨ψ, hψ, fun k U θ V hθ hV hlim => hup k U θ V hθ hV hlim⟩

/-- `K_k ⊂ ℬ`. -/
theorem ext_le_one_of_mem_limitSet (h : Records σ o φ) {k : ℕ} {U : MF}
    (hU : U ∈ limitSet σ o φ ψ k) : ext o U ≤ 1 := by
  obtain ⟨W, hW, hlim⟩ := hU
  have hcont : Tendsto (fun m => ext o (W m)) atTop (𝓝 (ext o U)) :=
    ((ext_continuous o).tendsto U).comp hlim
  exact le_of_tendsto hcont (hW.mono fun m hm => shortSet_subset_unitBall h (ψ m) k hm)

/-- `K_0` contains a nonzero foliation (a limit of normalized Kerckhoff maximizers). -/
theorem exists_ne_zero_mem_limitSet (hψ : Selected MF σ o φ ψ) :
    ∃ U ∈ (limitSet σ o φ ψ 0 : Set MF), U ≠ 0 := by
  have hex : ∀ i, ∃ V : MF, V ∈ shortSet σ o φ i 0 ∧ ext o V = 1 := by
    intro i
    obtain ⟨U, hU0, hU⟩ := kerckhoff_max (MF := MF) (σ^[φ i] o) o
    have ha : 0 < ext o U :=
      lt_of_le_of_ne (ext_nonneg o U) (fun h0 => hU0 ((ext_eq_zero o U).1 h0.symm))
    have hc0 : 0 ≤ (Real.sqrt (ext o U))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    have hc2 : (Real.sqrt (ext o U))⁻¹ ^ 2 * ext o U = 1 := by
      rw [inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']
    have hx : ext (σ^[φ i] o) U = Real.exp (-(2 * dist o (σ^[φ i] o))) * ext o U := by
      rw [hU, dist_comm (σ^[φ i] o) o, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, one_mul]
    refine ⟨(Real.sqrt (ext o U))⁻¹ • U, ?_, ?_⟩
    · simp only [shortSet, Set.mem_ofPred_eq, Nat.sub_zero]
      rw [ext_smul _ _ U hc0, hx, mul_left_comm, hc2, mul_one]
    · rw [ext_smul o _ U hc0, hc2]
  choose V hV hV1 using hex
  obtain ⟨U, -, θ, hθ, hlim⟩ := (unitBall_compact (MF := MF) o).tendsto_subseq
    (x := fun m => V (ψ m)) (fun m => by simp [hV1 (ψ m)])
  refine ⟨U, hψ.upper 0 U θ (fun m => V (ψ (θ m))) hθ (fun m => hV (ψ (θ m))) hlim, ?_⟩
  have h1 : ext o U = 1 := by
    have hcont : Tendsto (fun m => ext o (V (ψ (θ m)))) atTop (𝓝 (ext o U)) :=
      ((ext_continuous o).tendsto U).comp hlim
    have hconst : Tendsto (fun m => ext o (V (ψ (θ m)))) atTop (𝓝 1) := by simp [hV1]
    exact tendsto_nhds_unique hcont hconst
  intro hU0
  rw [hU0, (ext_eq_zero o (0 : MF)).2 rfl] at h1
  exact zero_ne_one h1

/-! ## Step 2: a single finite family -/

/-- Two elements of `K_0` have intersection number zero (Minsky's inequality on approximants). -/
theorem inter_eq_zero_of_mem_limitSet (h : Records σ o φ) (hψ : StrictMono ψ) {U V : MF}
    (hU : U ∈ limitSet σ o φ ψ 0) (hV : V ∈ limitSet σ o φ ψ 0) : inter U V = 0 := by
  obtain ⟨W, hW, hWlim⟩ := hU
  obtain ⟨W', hW', hW'lim⟩ := hV
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hW.and hW')
  have hshift : Tendsto (fun n : ℕ => n + M) atTop atTop := tendsto_add_atTop_nat M
  have hR : Tendsto (fun n : ℕ => dist o (σ^[φ (ψ (n + M))] o)) atTop atTop :=
    h.toInfty.comp (hψ.tendsto_atTop.comp hshift)
  have hε : Tendsto (fun n : ℕ => Real.exp (-(2 * dist o (σ^[φ (ψ (n + M))] o)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hR.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  refine inter_eq_zero_of_short (fun n => σ^[φ (ψ (n + M))] o) (fun n => W (n + M))
    (fun n => W' (n + M)) U V _ hε ?_ ?_ (hWlim.comp hshift) (hW'lim.comp hshift)
  · intro n
    simpa [shortSet] using (hM (n + M) (Nat.le_add_left _ _)).1
  · intro n
    simpa [shortSet] using (hM (n + M) (Nat.le_add_left _ _)).2

/-- The second inclusion of (2.4): `e^{-kD} K_k ⊂ K_0`, with `D = d(o, σ o)`. -/
theorem smul_mem_limitSet_zero (h : Records σ o φ) (hψ : StrictMono ψ) (k : ℕ) {U : MF}
    (hU : U ∈ limitSet σ o φ ψ k) :
    Real.exp (-(k * dist o (σ o))) • U ∈ limitSet σ o φ ψ 0 := by
  obtain ⟨W, hW, hWlim⟩ := hU
  have hc0 : 0 ≤ Real.exp (-(k * dist o (σ o))) := (Real.exp_pos _).le
  have hc2 : Real.exp (-(k * dist o (σ o))) ^ 2 = Real.exp (-(2 * (k * dist o (σ o)))) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  refine ⟨fun m => Real.exp (-(k * dist o (σ o))) • W m, ?_, ?_⟩
  · have hk : ∀ᶠ m in atTop, k ≤ φ (ψ m) :=
      (eventually_ge_atTop k).mono fun m hm => hm.trans ((h.mono.comp hψ).id_le m)
    filter_upwards [hW, hk] with m hm hkm
    simp only [shortSet, Set.mem_ofPred_eq, Nat.sub_zero] at hm ⊢
    have hd : dist (σ^[φ (ψ m) - k] o) (σ^[φ (ψ m)] o) ≤ k * dist o (σ o) := by
      have := orbit_dist_le σ h.nonexp o (φ (ψ m) - k) k
      rwa [Nat.sub_add_cancel hkm] at this
    rw [ext_smul _ _ (W m) hc0, hc2]
    calc Real.exp (-(2 * (k * dist o (σ o)))) * ext (σ^[φ (ψ m)] o) (W m)
        ≤ Real.exp (-(2 * (k * dist o (σ o)))) * (Real.exp (2 * (k * dist o (σ o))) *
            Real.exp (-(2 * dist o (σ^[φ (ψ m)] o)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          refine (kerckhoff_le (σ^[φ (ψ m) - k] o) (σ^[φ (ψ m)] o) (W m)).trans ?_
          exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) hm (ext_nonneg _ _) (Real.exp_pos _).le
      _ = Real.exp (-(2 * dist o (σ^[φ (ψ m)] o))) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · exact (smul_continuous.tendsto (Real.exp (-(k * dist o (σ o))), U)).comp
      (tendsto_const_nhds.prodMk_nhds hWlim)

/-- A nonzero foliation meets some simple class. -/
theorem exists_simple_inter_pos (x : T) {U : MF} (hU : U ≠ 0) :
    ∃ α ∈ (simple : Set MF), 0 < inter U α := by
  have hpos : 0 < ext x U :=
    lt_of_le_of_ne (ext_nonneg x U) (fun h0 => hU ((ext_eq_zero x U).1 h0.symm))
  have hlub := duality x U hU
  have hV : ∃ V : MF, 0 < inter U V := by
    by_contra hcon
    push Not at hcon
    have hub : (0 : ℝ) ∈ upperBounds
        {r : ℝ | ∃ V : MF, V ≠ 0 ∧ r = inter U V / Real.sqrt (ext x V)} := by
      rintro r ⟨V, -, rfl⟩
      have : inter U V = 0 := le_antisymm (hcon V) (inter_nonneg U V)
      simp [this]
    exact absurd (Real.sqrt_pos.2 hpos) (not_lt.2 (hlub.2 hub))
  obtain ⟨V, hVpos⟩ := hV
  have hopen : IsOpen {V : MF | 0 < inter U V} :=
    isOpen_lt continuous_const (inter_continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨V', hV'pos, c, hc, α, hα, rfl⟩ :=
    simple_dense.inter_open_nonempty _ hopen ⟨V, hVpos⟩
  refine ⟨α, hα, ?_⟩
  have h1 : inter U (c • α) = c * inter U α := by
    rw [inter_comm, inter_smul c α U hc, inter_comm]
  rw [Set.mem_ofPred_eq, h1] at hV'pos
  rcases (inter_nonneg U α).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero] at hV'pos; exact absurd hV'pos (lt_irrefl _)
  · exact h0

/-- A basis of the span of the intersection functions of a compatible family. -/
theorem exists_basis_of_compatible (K : Set MF) (hK : ∀ U ∈ K, ∀ V ∈ K, inter U V = 0)
    (hne : ∃ U ∈ K, interFun U ≠ 0) :
    ∃ (b : ℕ) (F : Fin b → MF), 0 < b ∧ (∀ ℓ, F ℓ ∈ K) ∧
      LinearIndependent ℝ (fun ℓ => interFun (F ℓ)) ∧
      ∀ U ∈ K, interFun U ∈ Submodule.span ℝ (Set.range fun ℓ => interFun (F ℓ)) := by
  classical
  obtain ⟨N, hN⟩ := finite_dim (MF := MF)
  let P : ℕ → Prop := fun m =>
    ∃ F : Fin m → MF, (∀ ℓ, F ℓ ∈ K) ∧ LinearIndependent ℝ (fun ℓ => interFun (F ℓ))
  have hPle : ∀ m, P m → m ≤ N := by
    rintro m ⟨F, hFK, hF⟩
    exact hN m F (fun i j => hK _ (hFK i) _ (hFK j)) hF
  have hP1 : P 1 := by
    obtain ⟨U, hU, hUne⟩ := hne
    exact ⟨fun _ => U, fun _ => hU, linearIndependent_unique_iff.2 hUne⟩
  have hPb : P (Nat.findGreatest P N) := Nat.findGreatest_spec (hPle 1 hP1) hP1
  have hb1 : 1 ≤ Nat.findGreatest P N := Nat.le_findGreatest (hPle 1 hP1) hP1
  obtain ⟨F, hFK, hF⟩ := hPb
  refine ⟨Nat.findGreatest P N, F, hb1, hFK, hF, fun U hU => ?_⟩
  by_contra hnot
  have hP' : P (Nat.findGreatest P N + 1) := by
    refine ⟨(Fin.cons U F : Fin (Nat.findGreatest P N + 1) → MF), fun ℓ => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) ℓ
      · simpa using hU
      · simpa using hFK i
    · have hcons : (fun ℓ : Fin (Nat.findGreatest P N + 1) =>
          interFun ((Fin.cons U F : Fin (Nat.findGreatest P N + 1) → MF) ℓ)) =
          (Fin.cons (interFun U) (fun ℓ => interFun (F ℓ)) :
            Fin (Nat.findGreatest P N + 1) → ↥(simple (MF := MF)) → ℝ) := by
        funext ℓ
        refine Fin.cases ?_ (fun i => ?_) ℓ <;> simp
      rw [hcons, linearIndependent_finCons]
      exact ⟨hF, hnot⟩
  have hle := Nat.le_findGreatest (hPle _ hP') hP'
  omega

/-- The coefficient bound: one constant `B` for every foliation of the unit ball whose
intersection function lies in the span of the `I_{F ℓ}`. -/
theorem exists_inter_bound (o : T) {b : ℕ} (F : Fin b → MF)
    (hF : LinearIndependent ℝ (fun ℓ => interFun (F ℓ))) (G : MF)
    (hG : ∀ V : MF, inter G V = ∑ ℓ, inter (F ℓ) V) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U : MF, ext o U ≤ 1 →
      interFun U ∈ Submodule.span ℝ (Set.range fun ℓ => interFun (F ℓ)) →
      ∀ α ∈ (simple : Set MF), inter U α ≤ B * inter G α := by
  obtain ⟨S, A, hA, hbound⟩ := exists_finset_coeff_bound (fun ℓ => interFun (F ℓ)) hF
  refine ⟨A * ∑ β ∈ S, Real.sqrt (ext o (β : MF)),
    mul_nonneg hA (Finset.sum_nonneg fun β _ => Real.sqrt_nonneg _), ?_⟩
  intro U hU hspan α hα
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hspan
  have hval : ∀ β : ↥(simple (MF := MF)), ∑ j, c j * interFun (F j) β = inter U (β : MF) := by
    intro β
    have := congrFun hc β
    simpa [interFun, Finset.sum_apply] using this
  have hcB : ∀ ℓ, |c ℓ| ≤ A * ∑ β ∈ S, Real.sqrt (ext o (β : MF)) := by
    intro ℓ
    refine (hbound c ℓ).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ => ?_) hA)
    rw [hval β]
    apply Real.abs_le_sqrt
    calc inter U (β : MF) ^ 2 ≤ ext o U * ext o (β : MF) := minsky o U β
      _ ≤ 1 * ext o (β : MF) := mul_le_mul_of_nonneg_right hU (ext_nonneg _ _)
      _ = ext o (β : MF) := one_mul _
  calc inter U α = ∑ j, c j * inter (F j) α := by
        have := hval ⟨α, hα⟩
        simpa [interFun] using this.symm
    _ ≤ ∑ j, (A * ∑ β ∈ S, Real.sqrt (ext o (β : MF))) * inter (F j) α :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hcB j)) (inter_nonneg _ _)
    _ = (A * ∑ β ∈ S, Real.sqrt (ext o (β : MF))) * inter G α := by
        rw [hG]; exact (Finset.mul_sum _ _ _).symm

/-! ## Step 3: the comparison at arbitrary `x` and `k` -/

omit [ProperSpace T] in
/-- Iterates of a map that does not expand distances do not expand distances. -/
theorem dist_iterate_le {σ : T → T} (hσ : ∀ x y, dist (σ x) (σ y) ≤ dist x y) (k : ℕ) (a b : T) :
    dist (σ^[k] a) (σ^[k] b) ≤ dist a b := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hσ _ _).trans ih

/-- The comparison of maxima before the limit. For `U` in `K_{i,0}` there is `W` in `K_{i,k}`
with `Ext_{σ^k x} U ≤ Ext_x W`: both sides are compared with `exp(2 d(x, x_{n_i - k}) - 2 R_i)`,
the left by distortion and nonexpansion, the right by a rescaled Kerckhoff maximizer. -/
theorem exists_mem_shortSet_ext_le (h : Records σ o φ) (x : T) {i k : ℕ} (hk : k ≤ φ i) {U : MF}
    (hU : U ∈ shortSet σ o φ i 0) :
    ∃ W ∈ (shortSet σ o φ i k : Set MF), ext (σ^[k] x) U ≤ ext x W := by
  simp only [shortSet, Set.mem_ofPred_eq, Nat.sub_zero] at hU ⊢
  obtain ⟨W', hW'0, hW'⟩ := kerckhoff_max (MF := MF) (σ^[φ i - k] o) x
  have ha : 0 < ext (σ^[φ i - k] o) W' :=
    lt_of_le_of_ne (ext_nonneg _ _) (fun h0 => hW'0 ((ext_eq_zero _ W').1 h0.symm))
  have hc0 : 0 ≤ Real.sqrt (Real.exp (-(2 * dist o (σ^[φ i] o))) / ext (σ^[φ i - k] o) W') :=
    Real.sqrt_nonneg _
  have hc2 : Real.sqrt (Real.exp (-(2 * dist o (σ^[φ i] o))) / ext (σ^[φ i - k] o) W') ^ 2 *
      ext (σ^[φ i - k] o) W' = Real.exp (-(2 * dist o (σ^[φ i] o))) := by
    rw [Real.sq_sqrt (div_nonneg (Real.exp_pos _).le ha.le), div_mul_cancel₀ _ ha.ne']
  refine ⟨Real.sqrt (Real.exp (-(2 * dist o (σ^[φ i] o))) / ext (σ^[φ i - k] o) W') • W', ?_, ?_⟩
  · rw [ext_smul _ _ W' hc0, hc2]
  · have hiter : σ^[φ i] o = σ^[k] (σ^[φ i - k] o) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hk]
    have hd : dist (σ^[φ i] o) (σ^[k] x) ≤ dist (σ^[φ i - k] o) x := by
      rw [hiter]; exact dist_iterate_le h.nonexp k _ x
    calc ext (σ^[k] x) U
        ≤ Real.exp (2 * dist (σ^[φ i] o) (σ^[k] x)) * ext (σ^[φ i] o) U := kerckhoff_le _ _ _
      _ ≤ Real.exp (2 * dist (σ^[φ i - k] o) x) * Real.exp (-(2 * dist o (σ^[φ i] o))) :=
          mul_le_mul (Real.exp_le_exp.2 (by linarith)) hU (ext_nonneg _ _) (Real.exp_pos _).le
      _ = ext x (Real.sqrt (Real.exp (-(2 * dist o (σ^[φ i] o))) / ext (σ^[φ i - k] o) W') • W') := by
          rw [ext_smul _ _ W' hc0, hW', mul_left_comm, hc2]

/-- For `F` in `K_0` there is `W` in `K_k` with `Ext_{σ^k x} F ≤ Ext_x W`
(the comparison of maxima, through Kerckhoff's formula and nonexpansion). -/
theorem exists_mem_limitSet_ext_le (h : Records σ o φ) (hψ : Selected MF σ o φ ψ) (x : T) (k : ℕ)
    {F : MF} (hF : F ∈ limitSet σ o φ ψ 0) :
    ∃ W ∈ (limitSet σ o φ ψ k : Set MF), ext (σ^[k] x) F ≤ ext x W := by
  obtain ⟨Fm, hFm, hFlim⟩ := hF
  have hk : ∀ᶠ m in atTop, k ≤ φ (ψ m) :=
    (eventually_ge_atTop k).mono fun m hm => hm.trans ((h.mono.comp hψ.mono).id_le m)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hFm.and hk)
  have hex : ∀ n : ℕ, ∃ W : MF, W ∈ shortSet σ o φ (ψ (n + M)) k ∧
      ext (σ^[k] x) (Fm (n + M)) ≤ ext x W := by
    intro n
    obtain ⟨hmem, hkm⟩ := hM (n + M) (Nat.le_add_left _ _)
    exact exists_mem_shortSet_ext_le h x hkm hmem
  choose W hWmem hWle using hex
  obtain ⟨W₀, -, θ, hθ, hWlim⟩ := (unitBall_compact (MF := MF) o).tendsto_subseq (x := W)
    (fun n => shortSet_subset_unitBall h _ k (hWmem n))
  have hθM : StrictMono fun m => θ m + M := fun a b hab => Nat.add_lt_add_right (hθ hab) M
  refine ⟨W₀, hψ.upper k W₀ (fun m => θ m + M) (fun m => W (θ m)) hθM
    (fun m => hWmem (θ m)) hWlim, ?_⟩
  have h1 : Tendsto (fun m => ext (σ^[k] x) (Fm (θ m + M))) atTop (𝓝 (ext (σ^[k] x) F)) :=
    ((ext_continuous (σ^[k] x)).tendsto F).comp (hFlim.comp hθM.tendsto_atTop)
  have h2 : Tendsto (fun m => ext x (W (θ m))) atTop (𝓝 (ext x W₀)) :=
    ((ext_continuous x).tendsto W₀).comp hWlim
  exact le_of_tendsto_of_tendsto' h1 h2 fun m => hWle (θ m)

/-! ## Assembly -/

/-- **Theorem 2.1 of version 10.** A self-map of `T` that does not expand distances and has an
unbounded forward orbit has a nonzero measured foliation `G` and a constant `C` with (2.3). The
proof is the one of Lemma 2.1 of version 8 after its first step: that step used strict contraction
and the absence of a fixed point only to get an unbounded orbit. -/
theorem theorem_2_1 : Theorem21 T MF := by
  intro σ hσ hunbounded
  obtain ⟨o, ho⟩ := hunbounded
  -- Step 1. The orbit of `o` is unbounded, so it has record times.
  have hunb : ¬ BddAbove (Set.range fun n : ℕ => dist o (σ^[n] o)) := by
    rintro ⟨M, hM⟩
    have hbdd : Bornology.IsBounded (Set.range fun n : ℕ => σ^[n] o) := by
      rw [Metric.isBounded_range_iff]
      refine ⟨M + M, fun m n => ?_⟩
      have h1 : dist o (σ^[m] o) ≤ M := hM ⟨m, rfl⟩
      have h2 : dist o (σ^[n] o) ≤ M := hM ⟨n, rfl⟩
      calc dist (σ^[m] o) (σ^[n] o) ≤ dist (σ^[m] o) o + dist o (σ^[n] o) := dist_triangle _ _ _
        _ ≤ M + M := by rw [dist_comm (σ^[m] o) o]; exact add_le_add h1 h2
    exact ho hbdd
  obtain ⟨φ, hφ, hφtop, hφrec⟩ := record_times (fun n : ℕ => dist o (σ^[n] o)) hunb
  have h : Records σ o φ :=
    { nonexp := hσ
      mono := hφ
      toInfty := hφtop
      record := hφrec }
  obtain ⟨ψ, hψ⟩ := exists_selected (MF := MF) h
  -- Step 2. A basis `F` from `K_0`, their sum `G`, and the constant `B`.
  have hcompat : ∀ U ∈ (limitSet σ o φ ψ 0 : Set MF), ∀ V ∈ (limitSet σ o φ ψ 0 : Set MF),
      inter U V = 0 := fun U hU V hV => inter_eq_zero_of_mem_limitSet h hψ.mono hU hV
  obtain ⟨U₁, hU₁, hU₁ne⟩ := exists_ne_zero_mem_limitSet hψ
  obtain ⟨α₁, hα₁, hα₁pos⟩ := exists_simple_inter_pos o hU₁ne
  have hU₁fun : interFun U₁ ≠ 0 := fun h0 => by
    have := congrFun h0 ⟨α₁, hα₁⟩
    simp only [interFun, Pi.zero_apply] at this
    exact hα₁pos.ne' this
  obtain ⟨b, F, hb, hFK, hFli, hspan⟩ :=
    exists_basis_of_compatible (limitSet σ o φ ψ 0) hcompat ⟨U₁, hU₁, hU₁fun⟩
  obtain ⟨G, hG⟩ := sum_compatible b F (fun i j => hcompat _ (hFK i) _ (hFK j))
  obtain ⟨B, hB, hBound⟩ := exists_inter_bound o F hFli G hG
  have hGne : G ≠ 0 := by
    intro hG0
    have hzero : ∀ V : MF, inter (0 : MF) V = 0 := fun V => by
      have := inter_smul (0 : ℝ) G V le_rfl
      rwa [MeasuredFoliations.zero_smul, zero_mul] at this
    have hF0 : interFun (F ⟨0, hb⟩) = 0 := by
      funext α
      have hsum : ∑ ℓ, inter (F ℓ) (α : MF) = 0 := by rw [← hG, hG0, hzero]
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun ℓ _ => inter_nonneg (F ℓ) (α : MF))).1 hsum
        ⟨0, hb⟩ (Finset.mem_univ _)
      simpa [interFun] using this
    exact hFli.ne_zero ⟨0, hb⟩ hF0
  -- Every element of every `K_k` is dominated by `G`, with the same constant.
  have key : ∀ (k : ℕ) (U : MF), U ∈ limitSet σ o φ ψ k → ∀ x : T, ext x U ≤ B ^ 2 * ext x G := by
    intro k U hU x
    set c : ℝ := Real.exp (-(k * dist o (σ o))) with hc
    have hcpos : 0 < c := Real.exp_pos _
    have hmem := hspan _ (smul_mem_limitSet_zero h hψ.mono k hU)
    have hfun : interFun (c • U) = c • interFun U := by
      funext α
      simp only [interFun, Pi.smul_apply, smul_eq_mul]
      exact inter_smul c U (α : MF) hcpos.le
    have hUspan : interFun U ∈ Submodule.span ℝ (Set.range fun ℓ => interFun (F ℓ)) := by
      have h2 := Submodule.smul_mem _ c⁻¹ hmem
      rwa [hfun, smul_smul, inv_mul_cancel₀ hcpos.ne', _root_.one_smul] at h2
    have hsimple := hBound U (ext_le_one_of_mem_limitSet h hU) hUspan
    exact ext_le_of_inter_le x U G B hB (inter_le_of_simple U G B hB hsimple)
  -- Step 3. The comparison, applied to each `F ℓ`.
  refine ⟨G, hGne, (b * B) ^ 2, fun x k => ?_⟩
  have hFle : ∀ ℓ, Real.sqrt (ext (σ^[k] x) (F ℓ)) ≤ B * Real.sqrt (ext x G) := by
    intro ℓ
    obtain ⟨W, hW, hle⟩ := exists_mem_limitSet_ext_le h hψ x k (hFK ℓ)
    have h1 : ext (σ^[k] x) (F ℓ) ≤ B ^ 2 * ext x G := hle.trans (key k W hW x)
    calc Real.sqrt (ext (σ^[k] x) (F ℓ)) ≤ Real.sqrt (B ^ 2 * ext x G) := Real.sqrt_le_sqrt h1
      _ = B * Real.sqrt (ext x G) := by
        rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
  have hsqrt : Real.sqrt (ext (σ^[k] x) G) ≤ b * B * Real.sqrt (ext x G) := by
    calc Real.sqrt (ext (σ^[k] x) G) ≤ ∑ ℓ, Real.sqrt (ext (σ^[k] x) (F ℓ)) :=
          sqrt_ext_sum_le (σ^[k] x) b F G hG
      _ ≤ ∑ _ℓ : Fin b, B * Real.sqrt (ext x G) := Finset.sum_le_sum fun ℓ _ => hFle ℓ
      _ = b * B * Real.sqrt (ext x G) := by simp [mul_assoc]
  calc ext (σ^[k] x) G = Real.sqrt (ext (σ^[k] x) G) ^ 2 := (Real.sq_sqrt (ext_nonneg _ _)).symm
    _ ≤ (b * B * Real.sqrt (ext x G)) ^ 2 := by
        gcongr
    _ = (b * B) ^ 2 * ext x G := by rw [mul_pow, Real.sq_sqrt (ext_nonneg _ _)]

/-- **Lemma 2.1** (the statement of version 8). It follows from Theorem 2.1: a strictly
contracting self-map of a proper space without a fixed point has no bounded orbit
(`exists_fixed_point_of_bounded_orbit`). -/
theorem lemma_2_1 [Nonempty T] : Lemma21 T MF := by
  intro σ hσ hfix
  obtain ⟨o⟩ := ‹Nonempty T›
  have hnonexp : ∀ x y, dist (σ x) (σ y) ≤ dist x y := fun x y => by
    by_cases hxy : x = y
    · subst hxy; simp
    · exact (hσ x y hxy).le
  have hunbounded : ∃ o : T, ¬ Bornology.IsBounded (Set.range fun n : ℕ => σ^[n] o) :=
    ⟨o, fun hbdd => by
      obtain ⟨y, hy⟩ := exists_fixed_point_of_bounded_orbit σ hσ o hbdd
      exact hfix y hy⟩
  exact theorem_2_1 σ hnonexp hunbounded

/-- Theorem 2.1 with a constant `C ≥ 1`. The quantifiers are
`∃ G ≠ 0, ∃ C ≥ 1, ∀ x, ∀ k, Ext_{σ^k x} G ≤ C · Ext_x G`: the foliation and the constant are
chosen before the point and the depth. It follows from `theorem_2_1` because extremal length is
not negative. -/
theorem theorem_2_1_one_le (σ : T → T) (hσ : ∀ x y, dist (σ x) (σ y) ≤ dist x y)
    (hunbounded : ∃ o : T, ¬ Bornology.IsBounded (Set.range fun n : ℕ => σ^[n] o)) :
    ∃ G : MF, G ≠ 0 ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (x : T) (k : ℕ), ext (σ^[k] x) G ≤ C * ext x G := by
  obtain ⟨G, hG, C, hC⟩ := theorem_2_1 (MF := MF) σ hσ hunbounded
  exact ⟨G, hG, max C 1, le_max_right C 1, fun x k =>
    (hC x k).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (ext_nonneg x G))⟩

/-- **Theorem 2.1 in the form of version 11** (`Thurston.Theorem21OneLe`). -/
theorem theorem_2_1_stated : Theorem21OneLe T MF :=
  fun σ hσ hunbounded => theorem_2_1_one_le σ hσ hunbounded

end Thurston
