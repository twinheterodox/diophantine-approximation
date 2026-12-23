module
public import EBlocks.Scaled
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {U m M : ℕ} {B T : ℝ}

theorem large_parameter (hb : 1 ≤ B) (ht : B*exp ((U:ℝ)^16) ≤ T) :
    (U:ℝ)^16 ≤ log T ∧ B*(U:ℝ)^16 ≤ T ∧ (log T)^2 ≤ 4*T := by
  have hp := (mul_pos (by linarith : 0 < B) (exp_pos _)).trans_le ht
  have hl := (Real.le_log_iff_exp_le hp).mpr ((le_mul_of_one_le_left (exp_pos _).le hb).trans ht)
  have hh : 0 ≤ log T := (by positivity : (0:ℝ) ≤ (U:ℝ)^16).trans hl
  have he : log T / 2 ≤ exp (log T / 2) := by linarith [add_one_le_exp (log T/2)]
  have hsq := pow_le_pow_left₀ (by positivity) he 2
  rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)*(log T/2) = log T by push_cast; ring,exp_log hp] at hsq
  refine ⟨hl,?_,by linarith⟩
  exact (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp ((U:ℝ)^16)])
    (show 0 ≤ B by linarith)).trans ht

theorem huge_log (hu : 513 ≤ U) (hl : (U:ℝ)^16 ≤ log T) :
    4 * 2048 * (U:ℝ) * (64*(U:ℝ)^2+8192) ≤ log T ∧ 8*8192^2 ≤ log T := by
  have hu' : (513:ℝ) ≤ U := by exact_mod_cast hu
  have hh : (513:ℝ)^4 ≤ (U:ℝ)^4 := pow_le_pow_left₀ (by norm_num) hu' _
  have h₃ : 1 ≤ (U:ℝ)^3 := one_le_pow₀ (by linarith)
  have h₇ : (U:ℝ)^7 ≤ log T := (pow_le_pow_right₀ (by linarith) (by decide)).trans hl
  have h₁ : (U:ℝ) ≤ (U:ℝ)^3 := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ U by linarith) (show 1 ≤ 3 by decide)
  constructor <;> linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (U:ℝ)^3 by positivity)]

theorem order_choice (hu : 513 ≤ U) (hl : (U:ℝ)^16 ≤ log T)
    (hs : (log T)^2 ≤ 4*T) :
    ∃ m : ℕ, 64*U^2 ≤ m ∧
      (orderAt U m:ℝ)*log T ≤ T ∧ T - T/8192 ≤ (orderAt U m:ℝ)*log T := by
  obtain ⟨ha,hb⟩ := huge_log hu hl
  have hp : 0 < log T := by linarith
  have ht : 0 ≤ T := by nlinarith
  have hU : (0:ℝ) < U := by exact_mod_cast (by omega : 0 < U)
  let x := T / (2048*U*log T)
  let m := ⌊x⌋₊
  have hfloor : (m:ℝ) ≤ x := Nat.floor_le (by unfold x; positivity)
  have hceil : x < (m:ℝ)+1 := Nat.lt_floor_add_one x
  have hh : 64*(U:ℝ)^2 + 8192 ≤ x := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_right ha hp.le]
  have hx : (orderAt U m:ℝ) = 2048*U*(m:ℝ) := by simp [orderAt]
  have hlo := (le_div_iff₀ (show 0 < 2048*(U:ℝ)*log T by positivity)).mp hfloor
  have hhi := (div_lt_iff₀ (show 0 < 2048*(U:ℝ)*log T by positivity)).mp hceil
  have hg : (8192:ℝ) ≤ x := by nlinarith
  have hf := (le_div_iff₀ (show 0 < 2048*(U:ℝ)*log T by positivity)).mp hg
  refine ⟨m,by exact_mod_cast (show 64*(U:ℝ)^2 ≤ m by linarith),?_⟩
  rw [hx]
  constructor <;> linarith

end EBlocks
