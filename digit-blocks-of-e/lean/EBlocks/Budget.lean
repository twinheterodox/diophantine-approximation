module
public import EBlocks.Size
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Real
open scoped Classical

variable {n K C d p b : ℕ}

theorem size_to_budget {A : ℝ} {W : ℕ} (hn : 2 ≤ n)
    (he : log W + 2.27*d + 8*p ≤ A) (hs : 49*A ≤ log (log n)) :
    exp ((dimension W d p (3*d) (1000*p) : ℝ)^49) ≤ n := by
  have hp : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  apply (le_log_iff_exp_le (by linarith : (0 : ℝ) < n)).mp
  calc
    _ ≤ (exp A)^49 := pow_le_pow_left₀ (by positivity)
      ((dimension_bound _ _ _).trans (exp_le_exp.mpr he)) _
    _ = exp (49*A) := by rw [← exp_nat_mul]; norm_num
    _ ≤ log n := (le_log_iff_exp_le (log_pos hp)).mp hs

theorem first_budget (hk : 32 ≤ K) (hx : 3000*(K : ℝ) ≤ log (log n))
    (hd : 32*d ≤ 400*K) (hp : p ≤ 4*K) :
    exp ((dimension (K*mesh 136) d p (3*d) (1000*p) : ℝ)^49) ≤ n := by
  have hk' : (32:ℝ) ≤ K := by exact_mod_cast hk
  have hn := long_prefix (n := n) (by linarith)
  apply size_to_budget (A := 1957*K/32) (le_trans (by decide) hn) _ (by linarith)
  have h₁ : (32:ℝ)*d ≤ 400*K := by exact_mod_cast hd
  have h₂ : (p:ℝ) ≤ 4*K := by exact_mod_cast hp
  rw [Nat.cast_mul]
  linarith [logW_first hk]

theorem second_budget (hc : 1 ≤ C) (hx : 100000000*(C : ℝ) ≤ log (log n))
    (hd : d ≤ 811900*C) (hp : p ≤ 5500*C) :
    exp ((dimension (11*C*mesh 800000) d p (3*d) (1000*p) : ℝ)^49) ≤ n := by
  have hc' : (1:ℝ) ≤ C := by exact_mod_cast hc
  have hn := long_prefix (n := n) (by linarith)
  apply size_to_budget (A := 1887048*C) (le_trans (by decide) hn) _ (by linarith)
  have h₁ : (d:ℝ) ≤ 811900*C := by exact_mod_cast hd
  have h₂ : (p:ℝ) ≤ 5500*C := by exact_mod_cast hp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  linarith [logW_second hc]

theorem time_lower (hb : 2 ≤ b) (hk : 2 ≤ K) (n : ℕ) :
    (n:ℝ) ≤ (↑(K*n):ℝ)*log b := by
  have he : log 2 ≤ log b := log_le_log (by norm_num) (by exact_mod_cast hb)
  have hk' : (2:ℝ) ≤ K := by exact_mod_cast hk
  have ht : 1 ≤ K*log (b:ℝ) := by nlinarith [log_two_gt_d9]
  rw [Nat.cast_mul,mul_right_comm]
  simpa using mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) n)

theorem log_den {j P t : ℕ} (hb : 2 ≤ b) (he : 1000*j < t*P) :
    log ((b : ℝ)^j) < t/1000 * ((P:ℝ)*log b) := by
  have he' : (1000:ℝ)*j < t*P := by exact_mod_cast he
  have hl : 0 < log (b:ℝ) := log_pos (by exact_mod_cast (show 1 < b by omega))
  rw [log_pow]
  linarith [mul_lt_mul_of_pos_right he' hl]

end EBlocks
