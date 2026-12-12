module

public import Weighted.Witness

@[expose] public section

noncomputable section
namespace Weighted
open Finset Filter Real

/-- Cumulative logarithm of the first n entries, indexed from zero. -/
def V (a : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, log (a i)

lemma V_mono (a : ℕ → ℕ) : Monotone (V a) := by
  intro n m h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => log_natCast_nonneg _)

lemma V_pos (a : ℕ → ℕ) (n : ℕ) : 0 ≤ V a n :=
  sum_nonneg (fun _ _ => log_natCast_nonneg _)

lemma V_succ (a : ℕ → ℕ) (n : ℕ) : V a (n+1) = V a n + log (a n) :=
  sum_range_succ _ _

lemma V_le (a : ℕ → ℕ) (ha : ∀ i, 0 < a i) (hm : Monotone a) (n r : ℕ) :
    V a (n+r) ≤ ((n:ℝ)+1) * (V a (n+r+1) - V a n) := by
  have hu : V a n ≤ (n:ℝ) * log (a (n+r)) := calc
    _ ≤ ∑ _i ∈ range n, log (a (n+r)) := by
      refine sum_le_sum fun i hi => log_le_log (by exact_mod_cast ha i) ?_
      exact_mod_cast hm ((mem_range.mp hi).le.trans (Nat.le_add_right ..))
    _ = _ := by simp
  have he := mul_le_mul_of_nonneg_left (V_mono a (show n ≤ n+r by omega))
    (Nat.cast_nonneg (α:=ℝ) n)
  rw [V_succ]
  linarith [log_natCast_nonneg (a (n+r))]

/-- The positive filter for a block of r+1 consecutive factors. -/
def block (a : ℕ → ℕ) (c : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => V a n
  | r+1 => c * block a c n r + log (a (n+r))

lemma block_bounds (a : ℕ → ℕ) (c : ℝ) (hc : 1 < c) (n r : ℕ) :
    V a (n+r) ≤ block a c n r ∧ block a c n r ≤ c^r * V a (n+r) := by
  induction r with
  | zero => simp [block]
  | succ r ih =>
    have h0 : 0 ≤ c := by linarith
    have hl := V_pos a (n+r)
    have ht := log_natCast_nonneg (a (n+r))
    rw [block, ← Nat.add_assoc, V_succ]
    constructor
    · exact add_le_add_left (ih.1.trans (le_mul_of_one_le_left (hl.trans ih.1) hc.le)) _
    · have he := le_mul_of_one_le_left ht (one_le_pow₀ hc.le (n := r+1))
      rw [pow_succ] at he ⊢
      linarith [mul_le_mul_of_nonneg_left ih.2 h0]

lemma block_identity (a : ℕ → ℕ) (c : ℝ) (n r : ℕ) :
    block a c (n+1) r - c * block a c n r =
    V a (n+r+1) - V a (n+r) - (c-1)*c^r * V a n := by
  induction r with
  | zero => simp only [block, Nat.add_zero, pow_zero]; ring
  | succ r ih =>
    rw [block, block, show n+1+r=n+r+1 by omega,
      ← Nat.add_assoc n r 1, V_succ a (n+r+1), pow_succ]
    rw [V_succ] at ih
    linear_combination c * ih

end Weighted
