module
public import EBlocks.Tables
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Real
open scoped Classical

def dimension (W d p j k : ℕ) := W * (j+d).choose d * (k+p).choose p

theorem estimate_choose {r : ℕ} (hr : 1 ≤ r) (d : ℕ) {x : ℝ} (hx : 0 < x) :
    ((r*d).choose d : ℝ) ≤ ((x+1)^r / x)^d := by
  rw [div_pow,← pow_mul,le_div_iff₀ (by positivity),mul_comm,add_pow]
  have he := single_le_sum (f := fun i => x^i * (1:ℝ)^(r*d-i) * ((r*d).choose i : ℝ))
    (fun i (_ : i ∈ range (r*d+1)) => by positivity)
    (show d ∈ range (r*d+1) from mem_range.mpr (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left d hr)))
  simpa only [one_pow,mul_one] using he

theorem estimate_y (d : ℕ) :
    ((3*d+d).choose d : ℝ) ≤ exp (2.27*d) := by
  rw [show 3*d+d = 4*d by omega,mul_comm (2.27:ℝ),exp_nat_mul]
  refine (estimate_choose (r := 4) (by decide) d (x := 1/3) (by norm_num)).trans ?_
  apply pow_le_pow_left₀ (by norm_num)
  calc
    _ ≤ ((2.7182818283:ℝ)*(0.135+1))^2 := by norm_num
    _ ≤ (exp 1*exp 0.135)^2 := pow_le_pow_left₀ (by norm_num)
      (mul_le_mul exp_one_gt_d9.le (add_one_le_exp _) (by norm_num) (exp_pos _).le) _
    _ = exp 2.27 := by rw [← exp_add,← exp_nat_mul]; norm_num

theorem estimate_x (p : ℕ) :
    ((1000*p+p).choose p : ℝ) ≤ exp (8*p) := by
  rw [show 1000*p+p = 1001*p by omega,mul_comm (8:ℝ),exp_nat_mul]
  refine (estimate_choose (r := 1001) (by decide) p (x := 1/1001) (by norm_num)).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (exp (1/1001))^1001 / (1/1001) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _) (by norm_num)
    _ = exp 1 * 1001 := by rw [← exp_nat_mul]; norm_num; ring
    _ ≤ exp 1 * (exp 1)^7 := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact le_trans (by norm_num : (1001:ℝ) ≤ 2.7182818283^7)
        (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)
    _ = exp 8 := by rw [← exp_nat_mul,← exp_add]; norm_num

theorem dimension_bound (W d p : ℕ) :
    (dimension W d p (3*d) (1000*p) : ℝ) ≤ exp (log W + 2.27*d + 8*p) := by
  unfold dimension
  push_cast
  rw [exp_add,exp_add]
  exact mul_le_mul (mul_le_mul (le_exp_log _) (estimate_y _) (by positivity) (exp_pos _).le)
    (estimate_x _) (by positivity) (by positivity)

theorem scale_log {A C k : ℝ} (ha : 0 < A) (hb : A ≤ exp k)
    (hk : 1 ≤ k) (hc : 1 ≤ C) : log (A*C) ≤ k*C := by
  have hp : 0 < C := by linarith
  rw [log_mul ha.ne' hp.ne']
  nlinarith [(log_le_iff_le_exp ha).mpr hb,log_le_sub_one_of_pos hp]

theorem logW_first {K : ℕ} (hk : 32 ≤ K) :
    log (K*mesh 136) ≤ 25*(K:ℝ)/32 := by
  have h : (32 : ℝ) ≤ K := by exact_mod_cast hk
  have hl : (27380416512 : ℝ) ≤ exp 25 := by
    have he := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 25
    rw [← exp_nat_mul] at he
    norm_num at he
    exact le_trans (by norm_num) he
  have e := scale_log (by norm_num) hl (by norm_num) (C := (K:ℝ)/32) (by linarith)
  rw [show (K:ℝ)*mesh 136 = 27380416512*(K/32:ℝ) by unfold mesh; push_cast; ring]
  linarith

theorem logW_second {C : ℕ} (hc : 1 ≤ C) :
    log (11*C*mesh 800000) ≤ 35*(C:ℝ) := by
  have h : (1 : ℝ) ≤ C := by exact_mod_cast hc
  have hl : (55364812800000 : ℝ) ≤ exp 35 := by
    have he := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 35
    rw [← exp_nat_mul] at he
    norm_num at he
    exact le_trans (by norm_num) he
  rw [show 11*(C:ℝ)*mesh 800000 = 55364812800000*C by unfold mesh; push_cast; ring]
  exact scale_log (by norm_num) hl (by norm_num) h

end EBlocks
