module

public import SmoothConvergents.Category

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Set


def rate (p r : ℕ) := log r / (4*factor p r 1)

theorem rate_pos {p r : ℕ} (hp : p.Prime) (hr : r.Prime) : 0 < rate p r :=
  div_pos (log_prime hr) (by have := hp.pos;unfold factor;positivity)

theorem linear_price (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hn : p ≠ r)
    (v m : ℕ) (hm : 0 < m) (h : Signed (p^v) (r^m) 1) :
    2*rate p r * (p:ℝ)^v ≤ m*log r := by
  have hx := hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hr).mpr hn)
  have hu := unit_bound p r 1 hp hr.one_lt hx hp.not_dvd_one m v hm (by simpa using h)
  have ht : (p:ℝ)^v ≤ (factor p r 1:ℝ)*(2*m) := by exact_mod_cast hu
  have hp' := hp.pos
  have hf : 0 < (factor p r 1:ℝ) := by unfold factor;positivity
  unfold rate
  field_simp
  linarith [mul_le_mul_of_nonneg_right ht (log_prime hr).le]

theorem tiny (p : ℕ) (hp : p.Prime) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ v : ℕ in atTop, log (2*(p:ℝ)^v) < c*(p:ℝ)^v := by
  filter_upwards [small_log p hp c hc] with v hv
  have hh : 1 ≤ (p:ℝ)^v := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  exact hv.trans_le (mul_le_mul_of_nonneg_left
    (sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩) hc.le)

theorem linear_lower (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hn : p ≠ r) :
    ∀ᶠ v : ℕ in atTop, ∀ u j : ℕ, p^v < r^u → r^u < 2*p^v →
      Signed (p^v) (r^u*r^j) 1 → rate p r * (p:ℝ)^v ≤ log ((r:ℝ)^j) := by
  filter_upwards [tiny p hp _ (rate_pos hp hr)] with v hv
  intro u j hu hu' hs
  rw [← pow_add] at hs
  have hm : 0 < u+j := by
    by_contra! h
    rw [show u=0 by omega,pow_zero] at hu
    exact (one_le_pow₀ hp.pos).not_gt hu
  have hh := linear_price p r hp hr hn v (u+j) hm hs
  have hpos := hr.pos
  have he := (log_lt_log (by positivity : 0 < (r:ℝ)^u)
    (by exact_mod_cast hu' : (r:ℝ)^u < 2*(p:ℝ)^v)).trans hv
  rw [log_pow] at he ⊢
  rw [Nat.cast_add] at hh
  linarith

theorem powers (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hn : p ≠ r)
    (l h : ℝ) (hl : 1 < l) (hlt : l < h) (N : ℕ) :
    ∃ v ≥ N, ∃ u : ℕ, l*(p:ℝ)^v < (r:ℝ)^u ∧ (r:ℝ)^u < h*(p:ℝ)^v := by
  have hl' : 0 < l := by linarith
  have hh : 0 < h := by linarith
  have hx := log_prime hr
  have hy := log_prime hp
  have hp' := hp.pos
  have hr' := hr.pos
  obtain ⟨M,hM⟩ := syndetic (log r) (log p) (-log h) (-log l) hx
    (independent_logs r p hr hp hn.symm) (neg_lt_neg (log_lt_log hl' hlt))
  obtain ⟨n,k,_,ha,hb⟩ := hM (-(N:ℝ)*log p)
  have hk : (k:ℝ) < 0 := neg_of_mul_neg_left (by
    linarith [log_pos hl,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hy.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hy.le] : (k:ℝ)*log r < 0) hx.le
  have hk' : k < 0 := by exact_mod_cast hk
  have he : ((-k).toNat:ℝ) = -(k:ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg]
  refine ⟨N+n,by omega,(-k).toNat,?_,?_⟩ <;>
    rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,he,Nat.cast_add] <;> linarith

end SmoothConvergents
