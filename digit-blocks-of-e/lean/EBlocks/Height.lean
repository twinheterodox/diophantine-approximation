module
public import EBlocks.Plateau
@[expose] public section
noncomputable section
namespace EBlocks
open Real
variable {N i R : ℕ} {T : ℝ}

theorem height_budget (hn : 10000 ≤ N) (hi : i ≤ N) (ht : exp ((N:ℝ)^49) ≤ T) :
    let H := heightAt N 64 i
    1 ≤ H ∧ 1000*(N:ℝ)^2*H ≤ T ∧
    (N:ℝ)^2*H * exp ((N:ℝ)^48) ≤ T := by
  have h : (10000:ℝ) ≤ N := by exact_mod_cast hn
  have hi' : (i:ℝ) ≤ N := by exact_mod_cast hi
  have h₁ : (1:ℝ) ≤ N := by linarith
  have h₂ : (N:ℝ)^2 ≤ (N:ℝ)^48 := pow_le_pow_right₀ h₁ (by decide)
  let H := heightAt N 64 i
  have hp : 1 ≤ H := one_le_pow₀ h₁
  have hl : (N:ℝ)^2*H * exp ((N:ℝ)^48) ≤ T := by
    apply le_trans _ ht
    rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (exp_pos _).ne',
      log_exp, log_mul (by positivity) (by positivity), log_pow]
    unfold H heightAt
    rw [log_pow]
    push_cast
    have h₃ : (2 + 64*(i:ℝ))*log N ≤ 66*(N:ℝ)^2 := by
      apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity : (0:ℝ) < N))
        (by positivity : 0 ≤ 2+64*(i:ℝ))).trans
      nlinarith [mul_le_mul_of_nonneg_right hi' (by positivity : (0:ℝ) ≤ N)]
    rw [show (49:ℕ) = 48+1 by decide,pow_succ (N:ℝ) 48]
    nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ N^48)]
  refine ⟨hp,?_,hl⟩
  have he : 1000 ≤ exp ((N:ℝ)^48) := by nlinarith [add_one_le_exp ((N:ℝ)^48)]
  rw [mul_assoc, mul_comm (1000:ℝ)]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans hl

theorem arithmetic_budget (hn : 10000 ≤ N) (hi : i ≤ N) (ht : exp ((N:ℝ)^49) ≤ T)
    (hr : R ≤ N) :
    let H := heightAt N 64 i
    let B₀ := (N:ℝ)^2*H
    let U := 513*(N:ℝ)*R
    B₀ * exp (U^16) ≤ T ∧ U^20*B₀ ≤ (N:ℝ)^64*H := by
  have h : (10000:ℝ) ≤ N := by exact_mod_cast hn
  have hr' : (R:ℝ) ≤ N := by exact_mod_cast hr
  have hu : 513*(N:ℝ)*R ≤ (N:ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ (N:ℝ)),
      mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (N:ℝ)^2)]
  obtain ⟨hh,_,h₁⟩ := height_budget hn hi ht
  dsimp only
  constructor
  · apply le_trans _ h₁
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    exact (pow_le_pow_left₀ (by positivity) hu 16).trans_eq (pow_mul (N:ℝ) 3 16).symm
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 20)
      (by positivity : 0 ≤ (N:ℝ)^2)).trans
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by decide)

end EBlocks
