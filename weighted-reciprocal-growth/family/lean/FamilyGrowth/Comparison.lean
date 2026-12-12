module

public import FamilyGrowth.Main
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

noncomputable section
namespace FamilyGrowth
open Finset

def poly (d : ℕ) (w : ℕ → ℕ) (x : ℝ) := ∑ i ∈ range d, (w i:ℝ) * x^i

lemma constant_poly {d : ℕ} {w : ℕ → ℕ} {m : ℕ} (h : ∀ i < d, w i = m) (x : ℝ) :
    poly d w x = (m:ℝ) * ∑ i ∈ range d, x^i := by
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

lemma poly_lt {d : ℕ} {w : ℕ → ℕ} {m : ℕ}
    (h : ∀ i < d, w i ≤ m) (hn : ¬ ∀ i < d, w i = m) {x : ℝ} (hx : 0 < x) :
    poly d w x < (m:ℝ) * ∑ i ∈ range d, x^i := by
  push Not at hn
  obtain ⟨i,hi,hne⟩ := hn
  rw [mul_sum]
  refine sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_right
    (by exact_mod_cast h j (mem_range.mp hj)) (pow_nonneg hx.le _)) ?_
  exact ⟨i,mem_range.mpr hi,mul_lt_mul_of_pos_right
    (by exact_mod_cast lt_of_le_of_ne (h i hi) hne) (pow_pos hx _)⟩

lemma poly_zero {d : ℕ} (hd : 0 < d) (w : ℕ → ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (w 0 : ℝ) ≤ poly d w x := by
  simpa only [poly,pow_zero,mul_one] using single_le_sum
    (f := fun i => (w i:ℝ)*x^i) (fun _ _ => by positivity) (mem_range.mpr hd)

lemma poly_extra {d : ℕ} {w : ℕ → ℕ} {x : ℝ} (hx : 0 < x) (hd : 0 < d)
    {i : ℕ} (hi : i < d) (hi0 : 0 < i) (hw : 0 < w i) :
    (w 0:ℝ) < poly d w x := by
  have h := sum_lt_sum (s := range d) (f := fun i => if i = 0 then (w 0:ℝ) else 0)
    (g := fun i => (w i:ℝ)*x^i) (fun j _ => by
      split
      · subst j; simp
      · positivity) ⟨i,mem_range.mpr hi, by rw [ite_eq_right hi0.ne']; positivity⟩
  simpa [poly,hd] using h

lemma cost_mono {d : ℕ} {w : ℕ → ℕ} (hd : 0 < d) (hw : 0 < w 0)
    {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    (x-1)^2 * poly d w x < (y-1)^2 * poly d w y := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < poly d w x := lt_of_lt_of_le (by positivity) (poly_zero hd w h0.le)
  have he : poly d w x ≤ poly d w y := by
    unfold poly; gcongr
  have hs : (x-1)^2 < (y-1)^2 := by nlinarith
  exact mul_lt_mul_of_pos_right hs h1 |>.trans_le
    (mul_le_mul_of_nonneg_left he (sq_nonneg _))

lemma geom_at {d : ℕ} (hd : 0 < d) {x : ℝ} (h : (x-1)*x^(d-1) = 1) :
    (x-1) * (∑ i ∈ range d, x^i) = x^(d-1) := by
  rw [mul_geom_sum]
  have he : x^(d-1)*x = x^d := by rw [← pow_succ, Nat.sub_add_cancel hd]
  linarith

lemma threshold {d : ℕ} {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    (x-1)*x^(d-1) < (y-1)*y^(d-1) := by
  have : 0 < x := by linarith
  exact (mul_lt_mul_of_pos_right (sub_lt_sub_right hxy 1) (pow_pos this (d-1))).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this.le hxy.le _) (by linarith))

lemma old_bound {k : ℕ} (hk : 0 < k) {v : ℕ → ℕ} {m : ℕ} (hm : 0 < m)
    (hv : ∀ i < k, v i ≤ m) {x : ℝ} (hx : 1 < x)
    (he : (x-1) * poly k v x = m * x^(k-1)) :
    1 ≤ (x-1)*x^(k-1) ∧ ((x-1)*x^(k-1) = 1 ↔ ∀ i < k, v i = m) := by
  have hx0 : 0 < x := by linarith
  have h1 : 0 < (m:ℝ) := by exact_mod_cast hm
  have he' : x^(k-1)*x=x^k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have hh : (x-1) * ((m:ℝ) * ∑ i ∈ range k, x^i) = m * (x^k-1) := by
    rw [mul_left_comm,mul_geom_sum]
  by_cases h : ∀ i < k, v i = m
  · rw [constant_poly h,hh] at he
    have hi := mul_left_cancel₀ h1.ne' he
    have heq : (x-1)*x^(k-1) = 1 := by linarith
    exact ⟨heq.ge,iff_of_true heq h⟩
  have hs := mul_lt_mul_of_pos_left (poly_lt hv h hx0) (show 0 < x-1 by linarith)
  rw [he,hh] at hs
  have hi := (mul_lt_mul_iff_right₀ h1).mp hs
  have hlt : 1 < (x-1)*x^(k-1) := by linarith
  exact ⟨hlt.le,iff_of_false hlt.ne' h⟩

end FamilyGrowth
