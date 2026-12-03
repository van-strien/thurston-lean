import Mathlib

/-!
# The interface for Section 2

Lean's library has no Teichmüller theory. This file lists, as assumptions, the classical facts
that Section 2 of the paper uses about

* `T`, Teichmüller space with the Teichmüller distance, and
* `MF`, the space of measured foliations.

Nothing in the two classes below is proved. Each field is one assumed fact, with the place where
the paper cites it. Everything stated after the classes is to be proved from these fields only.
-/

open Filter Topology

namespace Thurston

/-- Assumed facts about the space `MF` of measured foliations.
`c • U` multiplies the transverse measure of `U` by `c ≥ 0`, and `0` is the empty foliation. -/
class MeasuredFoliations (MF : Type*) [MetricSpace MF] [Zero MF] [SMul ℝ MF] where
  /-- The geometric intersection number `i(U, V)`. -/
  inter : MF → MF → ℝ
  /-- The simple closed curve classes, seen as measured foliations. -/
  simple : Set MF
  /-- Scaling by 1 changes nothing. -/
  one_smul : ∀ U : MF, (1 : ℝ) • U = U
  /-- Scaling twice is scaling by the product. -/
  mul_smul : ∀ (c d : ℝ) (U : MF), 0 ≤ c → 0 ≤ d → (c * d) • U = c • d • U
  /-- Scaling by 0 gives the empty foliation. -/
  zero_smul : ∀ U : MF, (0 : ℝ) • U = 0
  /-- Scaling is continuous. -/
  smul_continuous : Continuous fun p : ℝ × MF => p.1 • p.2
  /-- Intersection numbers are not negative. -/
  inter_nonneg : ∀ U V : MF, 0 ≤ inter U V
  /-- Intersection number is symmetric. -/
  inter_comm : ∀ U V : MF, inter U V = inter V U
  /-- Intersection number scales with the transverse measure. -/
  inter_smul : ∀ (c : ℝ) (U V : MF), 0 ≤ c → inter (c • U) V = c * inter U V
  /-- Intersection number is continuous in both arguments [FLP]. -/
  inter_continuous : Continuous fun p : MF × MF => inter p.1 p.2
  /-- Weighted simple closed curves are dense in `MF` [FLP]. -/
  simple_dense : Dense {V : MF | ∃ c : ℝ, 0 ≤ c ∧ ∃ α ∈ simple, V = c • α}
  /-- Foliations with pairwise zero intersection can be added, and intersection with any
  foliation is additive on the sum (paper, proof of Lemma 2.1, step 2). -/
  sum_compatible : ∀ (m : ℕ) (F : Fin m → MF), (∀ i j, inter (F i) (F j) = 0) →
    ∃ G : MF, ∀ V : MF, inter G V = ∑ i, inter (F i) V
  /-- Pairwise compatible foliations whose intersection functions on simple curves are linearly
  independent come in bounded number (paper, proof of Lemma 2.1, step 2: Hubbard–Masur and
  invariance of dimension). -/
  finite_dim : ∃ N : ℕ, ∀ (m : ℕ) (F : Fin m → MF), (∀ i j, inter (F i) (F j) = 0) →
    LinearIndependent ℝ (fun i : Fin m => fun α : simple => inter (F i) α) → m ≤ N

/-- Assumed facts about extremal length `Ext_x U` on Teichmüller space `T`. -/
class ExtremalLength (T : Type*) (MF : Type*) [MetricSpace T] [ProperSpace T]
    [MetricSpace MF] [Zero MF] [SMul ℝ MF] [MeasuredFoliations MF] where
  /-- The extremal length `Ext_x U` of the foliation `U` on the marked structure `x`. -/
  ext : T → MF → ℝ
  /-- Extremal length is not negative. -/
  ext_nonneg : ∀ (x : T) (U : MF), 0 ≤ ext x U
  /-- Only the empty foliation has extremal length zero. -/
  ext_eq_zero : ∀ (x : T) (U : MF), ext x U = 0 ↔ U = 0
  /-- Scaling the measure by `c` multiplies extremal length by `c²`. -/
  ext_smul : ∀ (x : T) (c : ℝ) (U : MF), 0 ≤ c → ext x (c • U) = c ^ 2 * ext x U
  /-- Extremal length is continuous in the foliation. -/
  ext_continuous : ∀ x : T, Continuous (ext x)
  /-- The unit ball of extremal length is compact. -/
  unitBall_compact : ∀ x : T, IsCompact {U : MF | ext x U ≤ 1}
  /-- Minsky's inequality `i(U, V)² ≤ Ext_x U · Ext_x V` [Min, Lemma 5.1]. -/
  minsky : ∀ (x : T) (U V : MF),
    MeasuredFoliations.inter U V ^ 2 ≤ ext x U * ext x V
  /-- The duality formula (2.1) of Gardiner–Masur [GM]:
  `√(Ext_x U) = sup over V ≠ 0 of i(U, V) / √(Ext_x V)`. -/
  duality : ∀ (x : T) (U : MF), U ≠ 0 →
    IsLUB {r : ℝ | ∃ V : MF, V ≠ 0 ∧ r = MeasuredFoliations.inter U V / Real.sqrt (ext x V)}
      (Real.sqrt (ext x U))
  /-- Kerckhoff's formula (2.2), the distortion half: `Ext_y U ≤ e^{2 d(x, y)} Ext_x U` [Ker]. -/
  kerckhoff_le : ∀ (x y : T) (U : MF), ext y U ≤ Real.exp (2 * dist x y) * ext x U
  /-- Kerckhoff's formula (2.2), the maximum is attained [Ker, Theorem 4]. -/
  kerckhoff_max : ∀ x y : T, ∃ U : MF, U ≠ 0 ∧ ext y U = Real.exp (2 * dist x y) * ext x U

/-! ## Statements to be proved from the interface

Each definition below is a statement, not a proof. A file `Thurston/Solved/<Name>.lean` proves it. -/

section Statements

open MeasuredFoliations ExtremalLength

variable (T MF : Type*) [MetricSpace T] [ProperSpace T] [MetricSpace MF] [Zero MF] [SMul ℝ MF]
  [MeasuredFoliations MF] [ExtremalLength T MF]

/-- An unbounded real sequence has record times: a strictly increasing sequence of indices along
which the values tend to infinity and each value is at least every earlier value. -/
def RecordTimes : Prop :=
  ∀ u : ℕ → ℝ, ¬ BddAbove (Set.range u) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i => u (φ i)) atTop atTop ∧
      ∀ i j, j ≤ φ i → u j ≤ u (φ i)

/-- For a map that does not expand distances, orbit points `k` steps apart are at distance at
most `k · d(o, σ o)`. -/
def OrbitDistLe : Prop :=
  ∀ σ : T → T, (∀ x y, dist (σ x) (σ y) ≤ dist x y) →
    ∀ (o : T) (n k : ℕ), dist (σ^[n] o) (σ^[n + k] o) ≤ k * dist o (σ o)

/-- The other half of the distortion bound in (2.2). -/
def DistortionLower : Prop :=
  ∀ (x y : T) (U : MF), Real.exp (-(2 * dist x y)) * ext x U ≤ ext y U

/-- If `i(U, V) ≤ B · i(G, V)` for every `V`, then `Ext_x U ≤ B² Ext_x G` (from duality). -/
def ExtLeOfInterLe : Prop :=
  ∀ (x : T) (U G : MF) (B : ℝ), 0 ≤ B → (∀ V : MF, inter U V ≤ B * inter G V) →
    ext x U ≤ B ^ 2 * ext x G

/-- If intersection with `G` is the sum of the intersections with the `F i`, then
`√(Ext_x G) ≤ ∑ √(Ext_x (F i))` (from duality). -/
def SqrtExtSumLe : Prop :=
  ∀ (x : T) (m : ℕ) (F : Fin m → MF) (G : MF), (∀ V : MF, inter G V = ∑ i, inter (F i) V) →
    Real.sqrt (ext x G) ≤ ∑ i, Real.sqrt (ext x (F i))

/-- A bound on intersection numbers that holds against simple curves holds against every
foliation (density and continuity). -/
def InterLeOfSimple : Prop :=
  ∀ (U G : MF) (B : ℝ), 0 ≤ B → (∀ α ∈ (simple : Set MF), inter U α ≤ B * inter G α) →
    ∀ V : MF, inter U V ≤ B * inter G V

/-- Limits of foliations that become short on the same structures have zero intersection
(from Minsky's inequality). -/
def InterEqZeroOfShort : Prop :=
  ∀ (y : ℕ → T) (U V : ℕ → MF) (U₀ V₀ : MF) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) →
    (∀ n, ext (y n) (U n) ≤ ε n) → (∀ n, ext (y n) (V n) ≤ ε n) →
    Tendsto U atTop (𝓝 U₀) → Tendsto V atTop (𝓝 V₀) → inter U₀ V₀ = 0

end Statements

end Thurston
