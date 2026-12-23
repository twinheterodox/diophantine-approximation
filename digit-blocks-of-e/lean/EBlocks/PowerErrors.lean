module
public import EBlocks.Discarded
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {M : Matrix ι ι ℤ} {B W : ℕ}

theorem power_size (hb : Fintype.card ι * W + (W+1) ≤ B)
    (hm : ∀ i j, |(M i j:ℝ)| ≤ W) (m : ℕ) (i j : ι) :
    |((M^m) i j:ℝ)| ≤ (B:ℝ)^m := by
  induction m generalizing j with
  | zero => by_cases h : i = j <;> simp [h]
  | succ m ih =>
    rw [pow_succ,Matrix.mul_apply,Int.cast_sum,pow_succ]
    apply (abs_sum_le_sum_abs _ _).trans
    have h (k : ι) : |(((M^m) i k*M k j:ℤ):ℝ)| ≤ (B:ℝ)^m*W := by
      rw [Int.cast_mul,abs_mul]
      exact mul_le_mul (ih k) (hm k j) (abs_nonneg _) (by positivity)
    apply (sum_le_sum (s := univ) (fun k _ => h k)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show Fintype.card ι*W ≤ B by omega))
      (by positivity)

theorem power_error (hb : Fintype.card ι*W+(W+1) ≤ B) (hm : ∀ i j, |(M i j:ℝ)| ≤ W)
    {S : ℕ → Set ι} {s : ℕ} {θ T : ℝ} {v : ι → ℝ} (ht : |θ| ≤ 1)
    (hmv : ∀ n < s, ∀ j ∈ S n, ∀ i, M i j ≠ 0 → i ∈ S (n+1))
    (he : ∀ n < s, ∀ j ∈ S n, |∑ i, (M i j:ℝ)*v i - θ*v j| ≤ (W+1:ℝ)*exp (-T))
    (m n : ℕ) (hn : n+m ≤ s) (j : ι) (hj : j ∈ S n) :
    |∑ i, ((M^m) i j:ℝ)*v i - θ^m*v j| ≤ (B:ℝ)^m * exp (-T) := by
  induction m generalizing n j with
  | zero => simp [Matrix.one_apply,ite_mul,(exp_pos _).le]
  | succ m ih =>
    have hns : n < s := by omega
    let u := fun k => (∑ i, ((M^m) i k:ℝ)*v i) - θ^m*v k
    have h (k : ι) : |(M k j:ℝ)*u k| ≤ W*((B:ℝ)^m*exp (-T)) := by
      by_cases hk : M k j = 0
      · rw [hk,Int.cast_zero,zero_mul,abs_zero]; positivity
      rw [abs_mul]
      exact mul_le_mul (hm _ _) (ih (n+1) (by omega) _ (hmv n hns j hj k hk))
        (abs_nonneg _) (by positivity)
    have hx : (∑ i, ((M^(m+1)) i j:ℝ)*v i) - θ^(m+1)*v j =
        ∑ k, (M k j:ℝ)*u k + θ^m*((∑ i, (M i j:ℝ)*v i)-θ*v j) := by
      simp only [pow_succ,Matrix.mul_apply,Int.cast_sum,sum_mul,Int.cast_mul,u,mul_sub,mul_sum]
      rw [sum_comm,sum_sub_distrib]
      simp only [mul_assoc,mul_left_comm]
      ring
    rw [hx]
    apply (abs_add_le _ _).trans
    have h' : |θ^m*((∑ i, (M i j:ℝ)*v i)-θ*v j)| ≤ (W+1:ℝ)*((B:ℝ)^m*exp (-T)) := by
      rw [abs_mul,abs_pow]
      refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)).trans ?_
      exact (he n hns j hj).trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ (by exact_mod_cast (show 1 ≤ B by omega))))
        (by positivity))
    apply (add_le_add ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (s := univ) (fun k _ => h k))) h').trans
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,← add_mul,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)

end EBlocks
