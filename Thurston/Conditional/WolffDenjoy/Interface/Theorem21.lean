import Thurston.Conditional.WolffDenjoy.Interface.Section2

/-!
# Theorem 2.1, as a statement against the Section 2 interface

Versions 10 and 11 of the manuscript (16 and 19 November 2026) state the main result of Section 2
for every 1-Lipschitz self-map of Teichmüller space that has an unbounded forward orbit. Version 11
states the constant as `C ≥ 1`; `Theorem21OneLe` is that form, and `Theorem21` is the form of
version 10, with no lower bound on `C`. Version 8 stated it
for the Thurston pullback without a fixed point (`Thurston.Lemma21`, in
`Thurston/Interface/Lemma21.lean`). That older statement follows from this one, because a strictly
contracting self-map of a proper space without a fixed point has no bounded orbit.

This file states the theorem. The proof is in `Thurston/Lemma21/Proof.lean`.

The manuscript states the theorem for the Teichmüller space of any connected orientable surface
of finite type without boundary, and treats the sphere with at most three punctures and the torus
first. Here `T` and `MF` are any spaces that satisfy the assumed facts of the Section 2 interface.
Whether those facts hold for every such surface is a question about the interface, not about this
statement. Version 11 says in a scope paragraph of Section 2 that they do.

`T` need not be assumed nonempty: the hypothesis gives a point with an unbounded orbit.
-/

namespace Thurston

open MeasuredFoliations ExtremalLength

variable (T MF : Type*) [MetricSpace T] [ProperSpace T] [MetricSpace MF] [Zero MF]
  [SMul ℝ MF] [MeasuredFoliations MF] [ExtremalLength T MF]

/-- Theorem 2.1 (version 10). If `σ` does not expand distances and has an unbounded forward orbit,
there are a nonzero measured foliation `G` and a constant `C` with
`Ext_{σ^k x} G ≤ C · Ext_x G` for every marked structure `x` and every `k ≥ 0`. -/
def Theorem21 : Prop :=
  ∀ σ : T → T,
    (∀ x y, dist (σ x) (σ y) ≤ dist x y) →
    (∃ o : T, ¬ Bornology.IsBounded (Set.range fun n : ℕ => σ^[n] o)) →
    ∃ G : MF, G ≠ 0 ∧ ∃ C : ℝ, ∀ (x : T) (k : ℕ), ext (σ^[k] x) G ≤ C * ext x G

/-- Theorem 2.1 as version 11 states it: `∃ G ≠ 0, ∃ C ≥ 1, ∀ x, ∀ k, Ext_{σ^k x} G ≤ C · Ext_x G`.
The foliation `G` and the constant `C` are chosen before the point `x` and the depth `k`. -/
def Theorem21OneLe : Prop :=
  ∀ σ : T → T,
    (∀ x y, dist (σ x) (σ y) ≤ dist x y) →
    (∃ o : T, ¬ Bornology.IsBounded (Set.range fun n : ℕ => σ^[n] o)) →
    ∃ G : MF, G ≠ 0 ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : T) (k : ℕ), ext (σ^[k] x) G ≤ C * ext x G

end Thurston
