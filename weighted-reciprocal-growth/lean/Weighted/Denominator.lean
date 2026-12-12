module

public import Weighted.Filter

@[expose] public section

noncomputable section
namespace Weighted
open Finset Real

/-- Multiplicity t r counts blocks of length r+1. -/
def denom (d : ℕ) (t a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ r ∈ range d, (∏ j ∈ range (r+1), a (n+j)) ^ t r

def clear (d : ℕ) (t a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ r ∈ range d, (∏ j ∈ range (n+r), a j) ^ t r

def W (d : ℕ) (t a : ℕ → ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  ∑ r ∈ range d, (t r:ℝ) * block a c n r

variable {a : ℕ → ℕ} (d : ℕ) (t : ℕ → ℕ) (ha : ∀ i, 0 < a i)
include ha in
lemma denom_pos (n : ℕ) : 0 < denom d t a n :=
  prod_pos (fun _ _ => pow_pos (prod_pos fun _ _ => ha _) _)

include ha in
lemma clear_pos (n : ℕ) : 0 < clear d t a n :=
  prod_pos (fun _ _ => pow_pos (prod_pos fun _ _ => ha _) _)

lemma denom_mono (hm : Monotone a) : Monotone (denom d t a) := by
  intro n m h
  unfold denom
  gcongr
  apply hm
  omega

lemma clears (a : ℕ → ℕ) (n i : ℕ) (hi : i < n) : denom d t a i ∣ clear d t a n := by
  unfold denom clear
  induction d with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ, prod_range_succ (fun q => (∏ j ∈ range (n+q), a j)^t q)]
    apply mul_dvd_mul ih
    apply pow_dvd_pow_of_dvd
    apply dvd_trans _ (prod_dvd_prod_of_subset (range (i+(r+1))) _ a (range_mono (by omega)))
    rw [prod_range_add a i (r+1)]
    exact dvd_mul_left _ _

include ha in
lemma log_clear (n : ℕ) : log (clear d t a n) =
    ∑ r ∈ range d, (t r:ℝ) * V a (n+r) := by
  have hp (i : ℕ) : (0:ℝ) < a i := by exact_mod_cast ha i
  unfold clear
  push_cast
  rw [log_prod (fun _ _ => (pow_pos (prod_pos fun _ _ => hp _) _).ne')]
  refine sum_congr rfl fun r _ => ?_
  rw [log_pow, log_prod (fun _ _ => (hp _).ne')]
  rfl

include ha in
lemma log_denom (n : ℕ) : log (denom d t a n) =
    ∑ r ∈ range d, (t r:ℝ) * (V a (n+r+1) - V a n) := by
  have hp (i : ℕ) : (0:ℝ) < a i := by exact_mod_cast ha i
  unfold denom
  push_cast
  rw [log_prod (fun _ _ => (pow_pos (prod_pos fun _ _ => hp _) _).ne')]
  refine sum_congr rfl fun r _ => ?_
  rw [log_pow, log_prod (fun _ _ => (hp _).ne')]
  unfold V
  rw [Nat.add_assoc n r 1,sum_range_add (fun j => log (a j)) n (r+1),add_sub_cancel_left]

end Weighted
