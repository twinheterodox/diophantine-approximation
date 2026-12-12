module

public import Weighted.Denominator

@[expose] public section

noncomputable section
namespace Weighted
open Finset Real Filter

variable (d : ℕ) (t a : ℕ → ℕ) (c : ℝ) (ha : ∀ i, 0 < a i) (hc : 1 < c)
include ha hc in
lemma clear_le (n : ℕ) : log (clear d t a n) ≤ W d t a c n := by
  rw [log_clear d t ha]
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (block_bounds a c hc n r).1
    (Nat.cast_nonneg _)

include ha hc in
lemma filter_le (hm : Monotone a) (n : ℕ) :
    W d t a c n ≤ c^d * ((n:ℝ)+1) * log (denom d t a n) := by
  rw [log_denom d t ha, mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [mul_left_comm _ (t r:ℝ),mul_assoc (c^d)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (block_bounds a c hc n r).2.trans ?_
  exact mul_le_mul (pow_le_pow_right₀ hc.le (mem_range.mp hr).le)
    (V_le a ha hm n r) (V_pos ..) (by positivity)

include ha in
lemma identity (root : (c-1) * (∑ r ∈ range d, (t r:ℝ) * c^r) = ∑ r ∈ range d, (t r:ℝ))
    (n : ℕ) :
    W d t a c (n+1) - c * W d t a c n = log (denom d t a n) - log (clear d t a n) := by
  rw [log_denom d t ha, log_clear d t ha]
  have he : (∑ r ∈ range d, (t r:ℝ) * block a c (n+1) r) -
      c * (∑ r ∈ range d, (t r:ℝ) * block a c n r) =
      (∑ r ∈ range d, (t r:ℝ) * V a (n+r+1)) - (∑ r ∈ range d, (t r:ℝ) * V a (n+r))
        - ((c-1)*(∑ r ∈ range d, (t r:ℝ)*c^r))*V a n := by
    simp only [mul_sum,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    linear_combination (t r:ℝ) * block_identity a c n r
  rw [root, sum_mul] at he
  unfold W
  simp only [mul_sub, sum_sub_distrib]
  linarith

include ha hc in
theorem irrational_blocks (hm : Monotone a) (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (root : (c-1) * (∑ r ∈ range d, (t r:ℝ) * c^r) = ∑ r ∈ range d, (t r:ℝ))
    {η τ : ℝ} (hη : 0 ≤ η) (hgap : η < τ)
    (hb' : ∀ᶠ i : ℕ in atTop, (b i:ℝ) ≤ ((i:ℝ)+1)^η)
    (hx' : ∀ᶠ i : ℕ in atTop, ((i:ℝ)+1)^(1+τ) ≤ (denom d t a i:ℝ))
    (hg : ∀ H : ℝ, ∃ᶠ i : ℕ in atTop, H*c^i < log (denom d t a i)) :
    Irrational (∑' i, term b (denom d t a) i) := by
  rintro ⟨z,hz⟩
  obtain ⟨K,hK,hw⟩ := log_witness _ _ _ hb (denom_pos d t ha) (clear_pos d t ha)
    (clears d t a) hη hgap hb' hx' z hz
  have hm' : Monotone (fun i => log (denom d t a i)) := by
    intro i j hij
    exact log_le_log (by exact_mod_cast denom_pos d t ha i)
      (by exact_mod_cast denom_mono d t hm hij)
  obtain ⟨H,hH⟩ := growth_bound _ _ _ c (c^d) K hc (by positivity) hK hm'
    (clear_le d t a c ha hc) (filter_le d t a c ha hc hm) (identity d t a c ha root) hw
  obtain ⟨i,hi,h⟩ := ((hg H).and_eventually hH).exists
  exact hi.not_ge h

end Weighted
