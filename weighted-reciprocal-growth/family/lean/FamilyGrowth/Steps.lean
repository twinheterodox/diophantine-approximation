module

public import Weighted.Denominator

@[expose] public section

namespace FamilyGrowth
open Finset

def extend (d : ℕ) (w : ℕ → ℕ) (i : ℕ) := if i < d then w i else 0
def step (d : ℕ) (w : ℕ → ℕ) (r : ℕ) := extend d w r - extend d w (r+1)

variable {d : ℕ} {w : ℕ → ℕ} (hw : ∀ i j, i ≤ j → j < d → w j ≤ w i)

include hw in
lemma down (r : ℕ) : extend d w (r+1) ≤ extend d w r := by
  unfold extend
  split_ifs <;> first | omega | apply hw <;> omega

include hw in
lemma step_eq (r : ℕ) : (step d w r : ℝ) = (extend d w r:ℝ) - extend d w (r+1) :=
  Nat.cast_sub (down hw r)

include hw in
lemma step_sum (i : ℕ) (hi : i < d) :
    (∑ r ∈ range d, if i ≤ r then step d w r else 0) = w i := by
  let u (r : ℕ) : ℝ := extend d w (max i r)
  have he (r : ℕ) : ((if i ≤ r then step d w r else 0 : ℕ):ℝ) = u r - u (r+1) := by
    unfold u
    split
    · rw [max_eq_right (by omega : i ≤ r), max_eq_right (by omega : i ≤ r+1), step_eq hw]
    · rw [max_eq_left (by omega : r ≤ i), max_eq_left (by omega : r+1 ≤ i)]
      simp
  have h := sum_range_sub' u d
  have hu : (∑ r ∈ range d, ((if i ≤ r then step d w r else 0 : ℕ):ℝ)) = (w i:ℝ) := by
    simp_rw [he]
    rw [h]
    unfold u
    rw [max_eq_right hi.le]
    simp [extend,hi]
  exact_mod_cast hu

include hw in
lemma denom_eq (a : ℕ → ℕ) (n : ℕ) :
    Weighted.denom d (step d w) a n = ∏ i ∈ range d, a (n+i) ^ w i := by
  unfold Weighted.denom
  have he (r : ℕ) (hr : r ∈ range d) :
      (∏ j ∈ range (r+1), a (n+j)) ^ step d w r =
        ∏ j ∈ range d, a (n+j) ^ (if j ≤ r then step d w r else 0) := by
    rw [← prod_pow]
    have hh : range (r+1) = (range d).filter (fun j => j ≤ r) := by
      ext i; simp only [mem_range,mem_filter]; rw [mem_range] at hr; omega
    rw [hh,prod_filter]
    refine prod_congr rfl fun i _ => ?_
    split <;> simp
  rw [prod_congr rfl he,prod_comm]
  refine prod_congr rfl fun i hi => ?_
  rw [Finset.prod_pow_eq_pow_sum, step_sum hw _ (mem_range.mp hi)]

include hw in
lemma transform (hd : 0 < d) (x : ℝ) :
    x * (∑ r ∈ range d, (step d w r:ℝ) * x^r) =
      (x-1) * (∑ i ∈ range d, (w i:ℝ) * x^i) + w 0 := by
  let u (r : ℕ) := (extend d w r:ℝ) * x^r
  have he : (∑ r ∈ range d, (u r - u (r+1))) = (w 0 : ℝ) := by
    rw [sum_range_sub']
    simp [u,extend,hd]
  rw [← he, mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [step_eq hw]
  unfold u
  rw [show extend d w r = w r by simp [extend,mem_range.mp hr], pow_succ]
  ring

include hw in
lemma root_step (hd : 0 < d) {c : ℝ} (hc : 1 < c)
    (h : (c-1)^2 * (∑ i ∈ range d, (w i:ℝ) * c^i) = w 0) :
    (c-1) * (∑ r ∈ range d, (step d w r:ℝ) * c^r) = ∑ r ∈ range d, (step d w r:ℝ) := by
  have hs := step_sum hw 0 hd
  simp only [Nat.zero_le, ite_true] at hs
  rw [← Nat.cast_sum,hs]
  apply mul_left_cancel₀ (show c ≠ 0 by linarith)
  linear_combination (c-1) * transform hw hd c + h

end FamilyGrowth
