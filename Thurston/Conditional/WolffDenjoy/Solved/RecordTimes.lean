import Mathlib
import Thurston.Conditional.WolffDenjoy.Interface.Section2
open Filter Topology

namespace Thurston

open MeasuredFoliations ExtremalLength

variable {T MF : Type*} [MetricSpace T] [ProperSpace T] [MetricSpace MF] [Zero MF] [SMul ℝ MF]
  [MeasuredFoliations MF] [ExtremalLength T MF]

/-- See `RecordTimes` in Thurston/Interface/Section2.lean for the statement. -/
theorem record_times : RecordTimes := by
  unfold RecordTimes
  intro u hunb
  set P : ℕ → Prop := fun n => ∀ j ≤ n, u j ≤ u n with hP
  -- every real is beaten by some value of `u`
  have hbdd : ∀ c : ℝ, ∃ k : ℕ, c < u k := by
    intro c
    by_contra h
    push Not at h
    exact hunb ⟨c, by rintro x ⟨k, rfl⟩; exact h k⟩
  -- some prefix maximum lies above `c`
  have hrec : ∀ c : ℝ, ∃ m : ℕ, P m ∧ c < u m := by
    intro c
    obtain ⟨k, hk⟩ := hbdd c
    obtain ⟨m, hm_mem, hm_max⟩ :=
      Finset.exists_max_image (Finset.range (k + 1)) u
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
    have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
    refine ⟨m, fun j hj => ?_, ?_⟩
    · exact hm_max j (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hj hm_le)))
    · exact lt_of_lt_of_le hk (hm_max k (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  -- prefix maxima are cofinal
  have hcof : ∀ n : ℕ, ∃ m ≥ n, P m := by
    intro n
    obtain ⟨M, _, hM_max⟩ :=
      Finset.exists_max_image (Finset.range (n + 1)) u
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    obtain ⟨m, hm_rec, hm_gt⟩ := hrec (u M)
    have hm_gt_n : n < m := by
      by_contra h
      push Not at h
      exact absurd (hM_max m (Finset.mem_range.mpr (Nat.lt_succ_of_le h))) (not_le.mpr hm_gt)
    exact ⟨m, le_of_lt hm_gt_n, hm_rec⟩
  -- hence the set of prefix maxima is infinite
  have hinf : (Set.ofPred P : Set ℕ).Infinite := by
    change ¬ (Set.ofPred P : Set ℕ).Finite
    intro hfin
    obtain ⟨N, hN⟩ := Set.Finite.bddAbove hfin
    obtain ⟨m, hm_ge, hm_rec⟩ := hcof (N + 1)
    exact absurd (hN hm_rec) (by omega)
  refine ⟨Nat.nth P, Nat.nth_strictMono (p := P) hinf, ?_, ?_⟩
  · rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨m, _, hmb⟩ := hrec b
    refine ⟨m, fun a ha => ?_⟩
    have hma : m ≤ Nat.nth P a :=
      le_trans ha (StrictMono.id_le (Nat.nth_strictMono (p := P) hinf) a)
    exact le_of_lt (lt_of_lt_of_le hmb (Nat.nth_mem_of_infinite (p := P) hinf a m hma))
  · intro i j hj
    exact Nat.nth_mem_of_infinite (p := P) hinf i j hj

end Thurston
