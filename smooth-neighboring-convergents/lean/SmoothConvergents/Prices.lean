module

public import SmoothConvergents.Numerator

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter


def low (p r s C : ℕ) := min (log r) (log s) / (2*C*√(p:ℝ))
def high (p r s : ℕ) := 5*√(p:ℝ)*(log r + log s)

variable {p r s C v : ℕ}

theorem low_pos (h : Primes p r s) (hC : 0 < C) : 0 < low p r s C :=
  div_pos (lt_min (log_prime h.2.1) (log_prime h.2.2.1))
    (by have := h.1.pos;positivity)

theorem high_pos (h : Primes p r s) : 0 < high p r s :=
  mul_pos (by have := h.1.pos;positivity) (add_pos (log_prime h.2.1) (log_prime h.2.2.1))

theorem lower_price (hp : Primes p r s) (hC : 0 < C) (A B : ℕ)
    (h : p^v ≤ (C*(A+B))^2*p) :
    2 * low p r s C * √((p:ℝ)^v) ≤ log (smooth r s A B) := by
  have pp := hp.1.pos
  let L := min (log r) (log s)
  have hl : 0 < L := lt_min (log_prime hp.2.1) (log_prime hp.2.2.1)
  have he : √((p:ℝ)^v) ≤ (C*((A:ℝ)+B))*√(p:ℝ) := by
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt (by positivity)]
    exact ⟨by positivity,by exact_mod_cast h⟩
  calc
    _ ≤ 2 * low p r s C * ((C*((A:ℝ)+B))*√(p:ℝ)) :=
      mul_le_mul_of_nonneg_left he (by have := low_pos hp hC; positivity)
    _ = A*L+B*L := by unfold low L;field_simp
    _ ≤ _ := by
      rw [price hp.2.1 hp.2.2.1]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg A))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg B))

theorem upper_price (hp : Primes p r s) (i j : ℕ)
    (hi : i ≤ 5*(p^(v+1)).sqrt) (hj : j ≤ 5*(p^(v+1)).sqrt) :
    log (smooth r s i j) ≤ high p r s * √((p:ℝ)^v) := by
  have ht : ((p^(v+1)).sqrt:ℝ) ≤ √((p:ℝ)^v)*√(p:ℝ) := by
    rw [← sqrt_mul (by positivity)]
    apply (le_sqrt (by positivity) (by positivity)).mpr
    rw [pow_two,← pow_succ]
    exact_mod_cast Nat.sqrt_le (p^(v+1))
  have hv (a : ℕ) (ha : a ≤ 5*(p^(v+1)).sqrt) :
      (a:ℝ) ≤ 5*(√((p:ℝ)^v)*√(p:ℝ)) := by
    exact le_trans (by exact_mod_cast ha : (a:ℝ) ≤ 5*((p^(v+1)).sqrt:ℝ))
      (mul_le_mul_of_nonneg_left ht (by norm_num))
  rw [price hp.2.1 hp.2.2.1]
  apply (add_le_add (mul_le_mul_of_nonneg_right (hv i hi) (log_prime hp.2.1).le)
    (mul_le_mul_of_nonneg_right (hv j hj) (log_prime hp.2.2.1).le)).trans
  unfold high
  exact le_of_eq (by ring)

theorem large_product (hp : Primes p r s)
    (i j : ℕ) (hi : (p^(v+1)).sqrt ≤ i) (hs : log (2*(p:ℝ)^v) < log r * √((p:ℝ)^v)/2) :
    p^v < smooth r s i j := by
  have pp := hp.1.pos
  have hu : 1 ≤ i := le_trans (Nat.sqrt_pos.mpr (pow_pos pp _)) hi
  have hh : √((p:ℝ)^v) < 2*i := by
    have hq : (p:ℝ)^v < ((i:ℝ)+1)^2 := by
      rw [pow_two]
      exact_mod_cast (Nat.sqrt_lt.mp (Nat.lt_succ_of_le
        ((Nat.sqrt_le_sqrt (Nat.pow_le_pow_right pp (by omega : v ≤ v+1))).trans hi)))
    have he := sqrt_lt_sqrt (by positivity) hq
    rw [sqrt_sq (by positivity)] at he
    linarith [show (1:ℝ) ≤ i by exact_mod_cast hu]
  have hlog := log_lt_log (by positivity : 0 < (p:ℝ)^v)
    (by linarith [pow_pos (by exact_mod_cast pp : 0 < (p:ℝ)) v] : (p:ℝ)^v < 2*(p:ℝ)^v)
  have he : log ((p:ℝ)^v) < log (smooth r s i j) := by
    rw [price hp.2.1 hp.2.2.1]
    linarith [mul_lt_mul_of_pos_left hh (log_prime hp.2.1),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (log_prime hp.2.2.1).le]
  exact_mod_cast (log_lt_log_iff (by positivity) (smooth_pos hp.2.1 hp.2.2.1 _ _)).mp he

end SmoothConvergents
