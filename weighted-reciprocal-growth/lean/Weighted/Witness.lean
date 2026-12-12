module

public import Weighted.Series

@[expose] public section

namespace Weighted
open Finset Filter Real

lemma two_bounds {F E r t C : ℝ} (ht : r < t) (hr : 0 < r)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (k : ℕ)
    (h : F ≤ E + C + r * log ((k:ℝ)+1)) (hx : t * log ((k:ℝ)+1) ≤ F) :
    let K := max (r+C) (t*(C+1)/(t-r))
    F ≤ E + K*((k:ℝ)+1) ∧ F ≤ K*(E+1) := by
  have ht0 : 0 < t := hr.trans ht
  constructor
  · apply h.trans
    apply le_trans _ (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_left (r+C) (t*(C+1)/(t-r)))
      (by positivity : (0:ℝ) ≤ k+1)) E)
    nlinarith [mul_le_mul_of_nonneg_left (log_le_self (by positivity : (0:ℝ) ≤ k+1)) hr.le,
      Nat.cast_nonneg (α:=ℝ) k]
  · apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_max_right (r+C) (t*(C+1)/(t-r))) (by positivity : 0 ≤ E+1))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < t-r)]
    linarith [mul_le_mul_of_nonneg_left h ht0.le, mul_le_mul_of_nonneg_left hx hr.le,
      mul_nonneg (mul_nonneg ht0.le hC) hE, show 0 < t from ht0]

lemma log_witness (b x D : ℕ → ℕ) (hb : ∀ i, 0 < b i) (hx : ∀ i, 0 < x i)
    (hd : ∀ n, 0 < D n) (hdiv : ∀ n i, i < n → x i ∣ D n)
    {η τ : ℝ} (hη : 0 ≤ η) (hgap : η < τ)
    (hb' : ∀ᶠ i : ℕ in atTop, (b i:ℝ) ≤ ((i:ℝ)+1)^η)
    (hx' : ∀ᶠ i : ℕ in atTop, ((i:ℝ)+1)^(1+τ) ≤ (x i:ℝ))
    (z : ℚ) (hz : (z:ℝ) = ∑' i, term b x i) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∃ k ≥ n,
      log (x k) ≤ log (D n) + K*((k:ℝ)+1) ∧ log (x k) ≤ K*(log (D n)+1) := by
  let p := 1+(τ-η)/2
  have hp : 1 < p := by unfold p; linarith
  have hs := series_sum b x hgap hb' hx'
  have hv0 (i : ℕ) : 0 ≤ majorant p i := by unfold majorant; positivity
  have hv := majorant_sum hp
  let C := (z.den:ℝ) * (∑' i, majorant p i) + 1
  have hc : 1 ≤ C := le_add_of_nonneg_left (mul_nonneg (by positivity) (tsum_nonneg hv0))
  have hc0 : 0 < C := zero_lt_one.trans_le hc
  have ht : p+η < 1+τ := by unfold p; linarith
  have hr : 0 < p+η := by linarith
  let K := max (p+η+log C) ((1+τ)*(log C+1)/(1+τ-(p+η)))
  refine ⟨K, lt_of_lt_of_le (add_pos_of_pos_of_nonneg hr (log_nonneg hc)) (le_max_left ..), ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb'.and hx')
  filter_upwards [eventually_ge_atTop N] with n hn
  have hp0 (i : ℕ) : 0 < term b x i :=
    div_pos (by exact_mod_cast hb i) (by exact_mod_cast hx i)
  have hd0 : (0:ℝ) < D n := by exact_mod_cast hd n
  have hT := ((summable_nat_add_iff n).mpr hs).tsum_pos (fun i => (hp0 _).le) 0 (hp0 _)
  obtain ⟨k,hk,hval⟩ := witness_index _ _ hv hs hv0 _ _ hd0 n
    (rational_lower b x D hb hx hd hdiv hs z hz n) hT
  obtain ⟨hb1,hx1⟩ := hN k (hn.trans hk)
  have hb2 : (0:ℝ) < b k := by exact_mod_cast hb k
  have hx2 : (0:ℝ) < x k := by exact_mod_cast hx k
  have hy : (0:ℝ) < k+1 := by positivity
  change 1 / ((k:ℝ)+1)^p < C * D n * ((b k:ℝ)/x k) at hval
  have hv1 := log_lt_log (by positivity) hval
  rw [log_div (by norm_num) (by positivity),log_one,log_rpow hy,
    log_mul (by positivity) (by positivity),log_mul hc0.ne' hd0.ne',
    log_div hb2.ne' hx2.ne'] at hv1
  have hu := log_le_log hb2 hb1
  have hl := log_le_log (by positivity) hx1
  rw [log_rpow hy] at hu hl
  exact ⟨k,hk,two_bounds ht hr (log_nonneg hc) (log_natCast_nonneg _) k (by linarith) hl⟩

end Weighted
