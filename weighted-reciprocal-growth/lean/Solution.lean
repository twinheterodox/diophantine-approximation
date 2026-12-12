module

public import Weighted

@[expose] public section

namespace Weighted
open Filter Real

lemma adjacent (a : ℕ → ℕ) (n : ℕ) :
    denom 2 (fun _ => 1) a n = a n ^ 2 * a (n+1) := by
  simp [denom, Finset.prod_range_succ]
  ring

/-- Theorem 1.2. Nondecreasing denominators and positive integer numerators. -/
theorem sqrt_three_general (a b : ℕ → ℕ) (ha : ∀ i, 0 < a i) (hm : Monotone a)
    (hb : ∀ i, 0 < b i) (η τ : ℝ) (hη : 0 ≤ η) (hgap : η < τ)
    (hb' : ∀ᶠ i : ℕ in atTop, (b i:ℝ) ≤ ((i:ℝ)+1)^η)
    (hx' : ∀ᶠ i : ℕ in atTop, ((i:ℝ)+1)^(1+τ) ≤ (a i:ℝ)^2 * a (i+1))
    (hg : ∀ H : ℝ, ∃ᶠ i : ℕ in atTop, H < Real.log (a i) / (Real.sqrt 3)^(i+1)) :
    Summable (fun i : ℕ => (b i:ℝ) / ((a i:ℝ)^2 * a (i+1))) ∧
    Irrational (∑' i : ℕ, (b i:ℝ) / ((a i:ℝ)^2 * a (i+1))) := by
  have he : (1:ℝ) < √3 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sqrt_nonneg (3:ℝ)]
  have hr : (√3-1) * (∑ r ∈ Finset.range 2, ((1:ℕ):ℝ) * (√3)^r) =
      ∑ _r ∈ Finset.range 2, ((1:ℕ):ℝ) := by
    norm_num [Finset.sum_range_succ]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hxa (i : ℕ) : a i ≤ denom 2 (fun _ => 1) a i := by
    rw [adjacent, sq]
    exact le_trans (Nat.le_mul_of_pos_right _ (ha i)) (Nat.le_mul_of_pos_right _ (ha _))
  have hx : ∀ᶠ i : ℕ in atTop, ((i:ℝ)+1)^(1+τ) ≤ (denom 2 (fun _ => 1) a i:ℝ) := by
    simpa [adjacent] using hx'
  have h := irrational_blocks 2 (fun _ => 1) a (√3) ha he hm b hb hr hη hgap hb' hx
    (large_terms ha he hg _ hxa)
  have s := series_sum _ _ hgap hb' hx
  unfold term at s h
  simpa [adjacent] using And.intro s h

/-- Theorem 1.1. A strictly increasing sequence and unit numerators. -/
theorem sqrt_three (a : ℕ → ℕ) (ha : ∀ i, 0 < a i) (hm : StrictMono a)
    (hg : ∀ H : ℝ, ∃ᶠ i : ℕ in atTop, H < Real.log (a i) / (Real.sqrt 3)^(i+1)) :
    Irrational (∑' i : ℕ, 1 / ((a i : ℝ)^2 * a (i+1))) := by
  have hsize : ∀ᶠ i : ℕ in atTop, ((i:ℝ)+1)^(1+(2:ℝ)) ≤ (a i:ℝ)^2 * a (i+1) := by
    refine Eventually.of_forall fun i => ?_
    rw [show (1:ℝ)+2 = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast, pow_succ]
    have h : (i:ℝ)+1 ≤ a i := by exact_mod_cast index_le ha hm i
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h 2)
      (h.trans (by exact_mod_cast hm.monotone (Nat.le_succ i))) (by positivity) (by positivity)
  simpa using (sqrt_three_general a (fun _ => 1) ha hm.monotone (fun _ => by decide)
    0 2 le_rfl (by norm_num) (by simp) hsize hg).2

end Weighted
