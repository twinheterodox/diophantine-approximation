module
public import EBlocks.OrderSize
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {U m M : ℕ} {B T : ℝ}

theorem round_product (ht : 0 < T) (hl : 8*8192^2 ≤ log T)
    (hm : 1 ≤ M) (hx : (M:ℝ)*log T ≤ T) (hy : T - T/8192 ≤ (M:ℝ)*log T) :
    T - T/4096 ≤ (M:ℝ)*log M ∧ (M:ℝ)*log M ≤ T := by
  have hM : 0 < (M:ℝ) := by exact_mod_cast hm
  have hp : 0 < log T := by linarith
  have ht' : (M:ℝ) ≤ T := by nlinarith
  have he : 2*log T ≤ exp (log T/8192) := by
    have hs : log T/16384 ≤ exp (log T/16384) := by linarith [add_one_le_exp (log T/16384)]
    have hq := pow_le_pow_left₀ (by positivity) hs 2
    rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)*(log T/16384) = log T/8192 by push_cast; ring] at hq
    nlinarith [mul_le_mul_of_nonneg_right hl hp.le]
  have hlog : log T ≤ log M + log T/8192 := by
    have hh : T ≤ (M:ℝ)*exp (log T/8192) := by
      linarith [mul_le_mul_of_nonneg_left he hM.le]
    simpa only [Real.log_mul hM.ne' (exp_pos _).ne',log_exp] using Real.log_le_log ht hh
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hlog hM.le],
    (mul_le_mul_of_nonneg_left (Real.log_le_log hM ht') hM.le).trans hx⟩

theorem order_budget (hu : 513 ≤ U) (hb : 1 ≤ B) (ht : B*exp ((U:ℝ)^16) ≤ T) :
    ∃ m : ℕ, 64*U^2 ≤ m ∧
      T - T/4096 ≤ (orderAt U m:ℝ)*log (orderAt U m) ∧
      (orderAt U m:ℝ)*log (orderAt U m) ≤ T ∧
      (U:ℝ)^10*(B+orderAt U m) ≤ T/4096 := by
  obtain ⟨hl,hB,hs⟩ := large_parameter hb ht
  obtain ⟨m,hm,hx,hy⟩ := order_choice hu hl hs
  have hp := (mul_pos (by linarith : 0 < B) (exp_pos _)).trans_le ht
  have hu' : 0 < U := by omega
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hM : 1 ≤ orderAt U m := by unfold orderAt; exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨hlo,hhi⟩ := round_product hp (huge_log hu hl).2 hM hx hy
  refine ⟨m,hm,hlo,hhi,?_⟩
  have h₆ : (8192:ℝ) ≤ (U:ℝ)^6 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 513) (by exact_mod_cast hu : (513:ℝ) ≤ U) 6
    linarith
  have hM' := (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (orderAt U m))).trans hx
  linarith [mul_le_mul_of_nonneg_right h₆ (show 0 ≤ (U:ℝ)^10*(B+orderAt U m) by positivity)]

end EBlocks
