module
public import EBlocks.MatrixPoly
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module Submodule Real Matrix
open scoped Classical
variable {ι : Type} [Fintype ι]

def actsWide (W : ℕ) (M : Matrix ι ι ℤ) (v : ι → ℝ) (t T : ℝ) (S : Set ι) : Prop :=
  |t| ≤ 1 ∧ (∀ i j, |(M i j:ℝ)| ≤ W) ∧
    ∀ j ∉ S, |(∑ i, (M i j:ℝ)*v i) - t*v j| ≤ (W+1:ℝ)*exp (-T)

theorem wide_small {N W : ℕ} (hw : W ≤ N) {H T t : ℝ} (hn : 100 ≤ N) (hh : 1 ≤ H)
    (hn' : Fintype.card ι ≤ N) {v : ι → ℝ} {S : Set ι} {M : Matrix ι ι ℤ}
    (ha : actsWide W M v t T S) {x : ι → ℤ} (hx : SmallVector v T (3*(N:ℝ)^2*H) x)
    (hz : ∀ i ∈ S, x i = 0) :
    SmallVector v T ((N:ℝ)^64*H) (M *ᵥ x) := by
  let B := 3*(N:ℝ)^2*H
  have hnr : (100:ℝ) ≤ N := by exact_mod_cast hn
  have hcard : (Fintype.card ι:ℝ) ≤ N := by exact_mod_cast hn'
  have hw' : (W:ℝ) ≤ N := by exact_mod_cast hw
  have cost : ((Fintype.card ι:ℝ)*(W+1)+1) * exp B ≤ exp ((N:ℝ)^64*H) := by
    have hc : (Fintype.card ι:ℝ)*(W+1)+1 ≤ exp (N+N:ℝ) := by
      rw [exp_add]
      apply le_trans _ (mul_self_le_mul_self (show 0 ≤ (N:ℝ)+1 by positivity) (add_one_le_exp (N:ℝ)))
      nlinarith [mul_le_mul hcard (add_le_add_left hw' (1:ℝ)) (by positivity) (by positivity)]
    apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    have hpow := pow_le_pow_right₀ (show (1:ℝ) ≤ N by linarith) (show 3 ≤ 64 by decide)
    have h₂ : (N:ℝ)+N+3*N^2 ≤ (N:ℝ)^3 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ N^2 by positivity) (show (0:ℝ) ≤ N-4 by linarith)]
    unfold B
    nlinarith [mul_le_mul_of_nonneg_right (h₂.trans hpow) (show 0 ≤ H by linarith)]
  constructor
  · intro i
    simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    have he (j : ι) (_ : j ∈ univ) : |(M i j:ℝ)*(x j:ℝ)| ≤ (W+1:ℝ)*exp B := by
      rw [abs_mul]
      exact mul_le_mul (by linarith [ha.2.1 i j]) (hx.1 j) (abs_nonneg _) (by positivity)
    apply (sum_le_sum he).trans
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by linarith : (Fintype.card ι:ℝ)*(W+1) ≤ Fintype.card ι*(W+1)+1)
      (exp_pos _).le).trans cost
  · let d := fun j => (∑ i, (M i j:ℝ)*v i) - t*v j
    have he (j : ι) (_ : j ∈ univ) : |(x j:ℝ)*d j| ≤ (W+1:ℝ)*exp (B-T) := by
      by_cases hj : j ∈ S
      · rw [hz j hj,Int.cast_zero,zero_mul,abs_zero]; positivity
      rw [abs_mul,sub_eq_add_neg B,exp_add,mul_left_comm ((W:ℝ)+1)]
      exact mul_le_mul (hx.1 j) (ha.2.2 j hj) (abs_nonneg _) (exp_pos _).le
    have expand : (∑ i, ((M *ᵥ x) i:ℝ)*v i) =
        (∑ j, (x j:ℝ)*d j) + t*(∑ j, (x j:ℝ)*v j) := by
      simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
      rw [sum_comm,Finset.mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      unfold d
      rw [mul_sub,Finset.mul_sum,mul_left_comm t,sub_add_cancel]
      exact sum_congr rfl fun i _ => by ring
    rw [expand]
    apply (abs_add_le _ _).trans
    have h₂ : |t*(∑ j, (x j:ℝ)*v j)| ≤ exp (B-T) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha.1).trans hx.2
    apply (add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum he)) h₂).trans
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,← add_one_mul,exp_sub,exp_sub,← mul_div_assoc]
    exact div_le_div_of_nonneg_right cost (exp_pos _).le

theorem wide_preserves {N W : ℕ} (hw : W ≤ N) {H T t : ℝ} (hn : 100 ≤ N) (hh : 1 ≤ H)
    (hn' : Fintype.card ι ≤ N) {v : ι → ℝ} {S : Set ι} {M : Matrix ι ι ℤ}
    (hp : relations v T H = relations v T ((N:ℝ)^64*H)) (ha : actsWide W M v t T S)
    {x : ι → ℚ} (hx : x ∈ relations v T H) (hz : ∀ i ∈ S, x i = 0) :
    M.map (Int.castRingHom ℚ) *ᵥ x ∈ relations v T H := by
  have hm := restricted_span hn hh hn' v S hx hz
  clear hx hz
  rw [hp]
  unfold restricted at hm
  induction hm using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨c,hc,rfl⟩ := h
    apply subset_span
    refine ⟨M *ᵥ c,wide_small hw hn hh hn' ha hc.1 hc.2,?_⟩
    ext i
    simp [Matrix.mulVec,dotProduct]
  | zero => simp
  | add _ _ _ _ ih ik => rw [mulVec_add]; exact add_mem ih ik
  | smul _ _ _ ih => rw [mulVec_smul]; exact Submodule.smul_mem _ _ ih

end EBlocks
