module
public import EBlocks.OrderRounding
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {U M d m h : ℕ} {B T b : ℝ}

theorem scale_cost (hu : 513 ≤ U) (hb : 1 ≤ B) (hm : 1 ≤ M) (hd : d ≤ M) :
    (M.factorial:ℝ)*((U:ℝ) * exp ((U:ℝ)^2*B) * M * exp ((U:ℝ)^9*(B+M))) *
      (2*(U:ℝ)*M)^d * exp (2*(U:ℝ)*M) ≤
    exp (((M:ℝ)+d)*log M + (U:ℝ)^10*(B+M)) := by
  have hu' : (513:ℝ) ≤ U := by exact_mod_cast hu
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hd' : (d:ℝ) ≤ M := by exact_mod_cast hd
  have hf : (M.factorial:ℝ) ≤ (M:ℝ)^M := by exact_mod_cast Nat.factorial_le_pow M
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hf (by positivity)) (by positivity)) (by positivity)).trans
  rw [← log_le_iff_le_exp (by positivity)]
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  rw [log_pow,log_pow,Real.log_mul (by positivity) (by positivity),log_exp,log_exp,log_exp]
  have h₁ : log U ≤ (U:ℝ)*M := by
    nlinarith [log_le_sub_one_of_pos (by positivity : 0 < (U:ℝ))]
  have h₂ : log M ≤ (U:ℝ)*M := by
    nlinarith [log_le_sub_one_of_pos (by positivity : 0 < (M:ℝ))]
  have h₃ : (d:ℝ)*log (2*U) ≤ 2*(U:ℝ)*M := by
    have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2*U))
      (Nat.cast_nonneg (α := ℝ) d)
    nlinarith
  have h₄ : 6*(U:ℝ)*M ≤ (U:ℝ)^2*M := by
    exact (show 6*(U:ℝ) ≤ (U:ℝ)^2 by nlinarith) |> fun he =>
      mul_le_mul_of_nonneg_right he (by positivity)
  have h₅ : (U:ℝ)^2+(U:ℝ)^9 ≤ (U:ℝ)^10 := by
    have hle : (U:ℝ)^2 ≤ (U:ℝ)^9 := pow_le_pow_right₀ (by linarith) (by decide)
    linarith [show 0 ≤ (U:ℝ)^9 by positivity,mul_le_mul_of_nonneg_right hu' (show 0 ≤ (U:ℝ)^9 by positivity)]
  linarith [mul_le_mul_of_nonneg_right h₅ (show 0 ≤ B+(M:ℝ) by positivity)]

end EBlocks
