import Mathlib
import Thurston.Conditional.WolffDenjoy.Interface.Section2
open Filter Topology

namespace Thurston

open MeasuredFoliations ExtremalLength

variable {T MF : Type*} [MetricSpace T] [ProperSpace T] [MetricSpace MF] [Zero MF] [SMul ℝ MF]
  [MeasuredFoliations MF] [ExtremalLength T MF]

/-- Iterates of a map that does not expand distances do not expand distances. -/
private lemma iterate_dist_le {T : Type*} [MetricSpace T] (σ : T → T)
    (h : ∀ x y, dist (σ x) (σ y) ≤ dist x y) (n : ℕ) (x y : T) :
    dist (σ^[n] x) (σ^[n] y) ≤ dist x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact le_trans (h _ _) ih

/-- The displacement of the `k`-th iterate is at most `k` times the first step. -/
private lemma dist_iterate_le {T : Type*} [MetricSpace T] (σ : T → T)
    (h : ∀ x y, dist (σ x) (σ y) ≤ dist x y) (o : T) (k : ℕ) :
    dist o (σ^[k] o) ≤ (k : ℝ) * dist o (σ o) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : dist (σ^[k] o) (σ^[k+1] o) ≤ dist o (σ o) := by
      have hp := iterate_dist_le σ h k o (σ o)
      have hk : σ^[k] (σ o) = σ^[k+1] o := (Function.iterate_succ_apply σ k o).symm
      rw [hk] at hp
      exact hp
    calc dist o (σ^[k+1] o)
        ≤ dist o (σ^[k] o) + dist (σ^[k] o) (σ^[k+1] o) := dist_triangle _ _ _
      _ ≤ (k : ℝ) * dist o (σ o) + dist o (σ o) := add_le_add ih hstep
      _ = (↑(k+1) : ℝ) * dist o (σ o) := by push_cast; ring

/-- See `OrbitDistLe` in Thurston/Interface/Section2.lean for the statement. -/
theorem orbit_dist_le : OrbitDistLe T := by
  intro σ h o n k
  have h1 : dist (σ^[n] o) (σ^[n + k] o) ≤ dist o (σ^[k] o) := by
    have hp := iterate_dist_le σ h n o (σ^[k] o)
    have hk : σ^[n] (σ^[k] o) = σ^[n + k] o := (Function.iterate_add_apply σ n k o).symm
    rwa [hk] at hp
  exact le_trans h1 (dist_iterate_le σ h o k)

end Thurston
