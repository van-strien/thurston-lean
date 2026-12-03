import Thurston.Conditional.WolffDenjoy.Interface.Section2

/-!
# Lemma 2.1, as a statement against the Section 2 interface

This file states the lemma. The proof is in `Thurston/Lemma21/Proof.lean`.

`T` is assumed nonempty. Without that the statement is false: for an empty `T` every hypothesis
holds, and the conclusion still asks for a nonzero foliation.
-/

namespace Thurston

open MeasuredFoliations ExtremalLength

variable (T MF : Type*) [MetricSpace T] [ProperSpace T] [Nonempty T] [MetricSpace MF] [Zero MF]
  [SMul ℝ MF] [MeasuredFoliations MF] [ExtremalLength T MF]

/-- Lemma 2.1. If the pullback `σ` strictly contracts distances and has no fixed point, there are
a nonzero measured foliation `G` and a constant `C` with `Ext_{σ^k x} G ≤ C · Ext_x G` for every
marked structure `x` and every `k ≥ 0`. -/
def Lemma21 : Prop :=
  ∀ σ : T → T,
    (∀ x y, x ≠ y → dist (σ x) (σ y) < dist x y) →
    (∀ x, σ x ≠ x) →
    ∃ G : MF, G ≠ 0 ∧ ∃ C : ℝ, ∀ (x : T) (k : ℕ), ext (σ^[k] x) G ≤ C * ext x G

end Thurston
