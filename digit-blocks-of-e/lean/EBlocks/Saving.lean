module
public import EBlocks.ScaleCost
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {U M d m h : ℕ} {B T b : ℝ}

theorem weight_exact (hw : ValidWeight b) (U m : ℕ) :
    (vanishing U m b:ℝ) = (m:ℝ) + (1+b+1/512)*orderAt U m := by
  unfold vanishing orderAt
  push_cast
  rw [(units_eq hw).1]
  ring

theorem saving (hb : ValidWeight b) (ht : 0 ≤ T) (hd : d ≤ m)
    (hm : 1 ≤ orderAt U m)
    (hl : T - T/4096 ≤ (orderAt U m:ℝ)*log (orderAt U m))
    (hh : (orderAt U m:ℝ)*log (orderAt U m) ≤ T)
    (he : (U:ℝ)^10*(B+orderAt U m) ≤ T/4096) :
    ((orderAt U m:ℝ)+d)*log (orderAt U m) + (U:ℝ)^10*(B+orderAt U m) ≤
      (vanishing U m b:ℝ)*log (orderAt U m) + (-b-1/1024)*T := by
  rw [weight_exact hb]
  let X := (orderAt U m:ℝ)*log (orderAt U m)
  have hlow : 0 ≤ T-X := sub_nonneg.mpr hh
  have hw : b + 1/512 ≤ 1 := by linarith [hb.2.1]
  have hi := mul_le_mul_of_nonneg_right hw hlow
  unfold X at hi
  have hm' : (1:ℝ) ≤ orderAt U m := by exact_mod_cast hm
  have hd' : (d:ℝ) ≤ m := by exact_mod_cast hd
  linarith [mul_le_mul_of_nonneg_right hd' (Real.log_nonneg hm')]

theorem scaled_small (hu : 513 ≤ U) (hb : 1 ≤ B) (ht : 0 ≤ T)
    (hw : ValidWeight b) (hd : d ≤ m) (hm : 1 ≤ orderAt U m)
    (hl : T - T/4096 ≤ (orderAt U m:ℝ)*log (orderAt U m))
    (hh : (orderAt U m:ℝ)*log (orderAt U m) ≤ T)
    (he : (U:ℝ)^10*(B+orderAt U m) ≤ T/4096) (y : ℝ)
    (hy : let r := orderAt U m
      (r:ℝ)^vanishing U m b * |y| ≤
        (r.factorial:ℝ)*((U:ℝ) * exp ((U:ℝ)^2*B) * r * exp (heightLimit U m B)) *
          (2*(U:ℝ)*r)^d * exp (2*(U:ℝ)*r)) :
    |y| ≤ exp ((-b-1/1024)*T) := by
  let r := orderAt U m
  have hr : d ≤ orderAt U m := hd.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hp : (0:ℝ) < r := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)^vanishing U m b by positivity)
  apply (hy.trans (scale_cost hu hb hm hr)).trans
  apply (exp_le_exp.mpr (saving hw ht hd hm hl hh he)).trans
  rw [exp_add,exp_nat_mul,exp_log hp]

end EBlocks
