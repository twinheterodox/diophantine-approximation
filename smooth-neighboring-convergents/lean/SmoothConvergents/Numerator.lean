module

public import SmoothConvergents.Rotation

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter


def smooth (r s u w : ℕ) := r^u*s^w

theorem smooth_pos {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (u w : ℕ) :
    0 < (smooth r s u w:ℝ) := by
  have := hr.pos
  have := hs.pos
  unfold smooth; positivity

theorem price {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (u w : ℕ) :
    log (smooth r s u w) = u*log r + w*log s := by
  have := hr.pos
  have := hs.pos
  unfold smooth
  push_cast
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]

/-- For every sufficiently large scale the second exponent can be
bounded independently of the scale. -/
theorem numerator (r s : ℕ) (hr : r.Prime) (hs : s.Prime) (hn : r ≠ s)
    (l h : ℝ) (hl : 0 < l) (hlt : l < h) :
    ∃ M : ℕ, ∀ᶠ y : ℝ in atTop, ∃ u w : ℕ, w ≤ M ∧
      l*y < smooth r s u w ∧ (smooth r s u w:ℝ) < h*y := by
  obtain ⟨M,hM⟩ := syndetic (log r) (log s) (log l) (log h) (log_prime hr)
    (independent_logs r s hr hs hn) (log_lt_log hl hlt)
  have hh := hl.trans hlt
  refine ⟨M,?_⟩
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually
    (eventually_gt_atTop (M*log s-log l))] with y hy hlog
  obtain ⟨w,k,hw,ha,hb⟩ := hM (log y)
  have hk : 0 < (k:ℝ)*log r := by
    have hw' : (w:ℝ)*log s ≤ M*log s :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (log_prime hs).le
    linarith
  have hk' : 0 < k := by
    exact_mod_cast pos_of_mul_pos_left hk (log_prime hr).le
  refine ⟨k.toNat,w,hw,?_,?_⟩
  · rw [← log_lt_log_iff (by positivity) (smooth_pos hr hs _ _),price hr hs,
      log_mul hl.ne' hy.ne',← Int.cast_natCast (R:=ℝ) k.toNat,Int.toNat_of_nonneg hk'.le]
    exact ha
  rw [← log_lt_log_iff (smooth_pos hr hs _ _) (by positivity),price hr hs,
    log_mul hh.ne' hy.ne',← Int.cast_natCast (R:=ℝ) k.toNat,Int.toNat_of_nonneg hk'.le]
  exact hb

theorem small_log (p : ℕ) (hp : p.Prime) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ v : ℕ in atTop, log (2*(p:ℝ)^v) < c*√((p:ℝ)^v) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hu : 1 < √(p:ℝ) := by simpa using sqrt_lt_sqrt (by norm_num) hp'
  have ht := ((tendsto_pow_const_div_const_pow_of_one_lt 0 hu).const_mul (log 2)).add
    ((tendsto_pow_const_div_const_pow_of_one_lt 1 hu).mul_const (log p))
  simp only [mul_zero,zero_mul,add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with v hv
  have he : √((p:ℝ)^v) = (√(p:ℝ))^v := by
    apply (sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    rw [← mul_pow,mul_self_sqrt (by positivity)]
  rw [he,log_mul (by norm_num) (by positivity),log_pow,← div_lt_iff₀ (by positivity)]
  simp only [pow_zero,pow_one] at hv
  convert hv using 1;ring

end SmoothConvergents
