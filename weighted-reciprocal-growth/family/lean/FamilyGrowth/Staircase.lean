module

public import FamilyGrowth.Products

@[expose] public section
namespace FamilyGrowth
open Finset

private lemma stair_identity (d : ℕ) (x : ℝ) :
    (x-1)^2 * poly d (fun i => d-i) x = x^(d+1) - (d+1:ℝ)*x + d := by
  induction d with
  | zero => simp [poly]
  | succ d ih =>
    have hs : poly (d+1) (fun i => d+1-i) x =
        (d+1:ℝ) + x * poly d (fun i => d-i) x := by
      unfold poly
      rw [sum_range_succ', mul_sum, add_comm]
      simp only [Nat.add_sub_add_right, Nat.sub_zero, Nat.cast_add, Nat.cast_one, pow_zero, mul_one]
      congr 1
      exact sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [hs, mul_add, ← mul_assoc _ x, mul_comm _ x, mul_assoc, ih]
    push_cast
    rw [pow_succ x (d+1)]
    ring

/-- For a staircase of any positive length the two defining equations are equivalent. -/
theorem staircase (d : ℕ) (hd : 0 < d) (c : ℝ) (hc : 1 < c) :
    (c-1)^2 * poly d (fun i => d-i) c = (d:ℝ) ↔ c = (d+1:ℝ) ^ (1/(d:ℝ)) := by
  have h : 0 < c := by linarith
  rw [stair_identity, pow_succ, one_div]
  constructor
  · intro he
    have hp : c^d = (d+1:ℝ) := mul_right_cancel₀ h.ne' (by linarith)
    exact (Real.pow_rpow_inv_natCast h.le hd.ne').symm.trans
      (congrArg (fun x : ℝ => x ^ (d:ℝ)⁻¹) hp)
  · intro he
    have hp : c^d = (d+1:ℝ) := by
      rw [he, Real.rpow_inv_natCast_pow (by positivity) hd.ne']
    rw [hp]
    ring

/-- The weights (3,2,1) give the cube root of four. -/
theorem three_two_one (c : ℝ) (hc : 1 < c) :
    (c-1)^2 * (3 + 2*c + c^2) = 3 ↔ c = (4:ℝ) ^ (1/(3:ℝ)) := by
  have h := staircase 3 (by decide) c hc
  norm_num [poly, sum_range_succ] at h
  exact h

end FamilyGrowth
