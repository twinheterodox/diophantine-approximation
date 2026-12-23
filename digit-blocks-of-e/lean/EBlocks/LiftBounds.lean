module
public import EBlocks.Complete
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι κ R : Type} [Fintype ι] [Fintype κ] [Fintype R] {B T : ℝ} {D J : ℕ}

def ValidWeight (b : ℝ) :=
  -395/1024 ≤ b ∧ b ≤ 629/1024 ∧ ∃ d : ℤ, b = (d:ℝ)/1024

def liftWeight (β : R → ℝ)
    (τ : Fin (J+D) × R → (Fin J × R) ⊕ (Fin (J+D) × R)) (i : Fin (J+D) × R) : ℝ :=
  Sum.elim (fun x => β x.2) (fun _ => 629/1024) (τ i)

omit [Fintype R] in
theorem valid_lift {β : R → ℝ} (hb : ∀ i, ValidWeight (β i))
    (τ : Fin (J+D) × R → (Fin J × R) ⊕ (Fin (J+D) × R)) (i : Fin (J+D) × R) :
    ValidWeight (liftWeight β τ i) := by
  unfold liftWeight
  cases τ i with
  | inl x => exact hb x.2
  | inr _ => exact ⟨by norm_num,le_rfl,629,by norm_num⟩

theorem weight_mean {β : R → ℝ} (hb : (∑ i, β i) ≤ -(Fintype.card R:ℝ)/128)
    {τ : Fin (J+D) × R → (Fin J × R) ⊕ (Fin (J+D) × R)} (hτ : Covers τ)
    (hj : J = 512*D) :
    ∑ i, liftWeight β τ i ≤ -(Fintype.card (Fin (J+D) × R):ℝ)/160 := by
  unfold liftWeight
  rw [filled_sum hτ,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  simp only [Fintype.card_prod,Fintype.card_fin,hj,Nat.cast_add,Nat.cast_mul]
  push_cast
  have h := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) D)
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (Nat.cast_nonneg (α := ℝ) (Fintype.card R))]

omit [Fintype ι] [Fintype κ] in
theorem fill_size {a : κ → ι → ℤ} (ha : ∀ i l, |(a i l:ℝ)| ≤ exp B) (hb : 0 ≤ B)
    (τ : ι → κ ⊕ ι) (i l : ι) : |(fillRows a τ i l:ℝ)| ≤ exp B := by
  rw [fillRows,of_apply]
  cases τ i with
  | inl k => exact ha k l
  | inr k =>
    by_cases h : l = k <;> simp [h,one_le_exp hb,(exp_pos B).le]

theorem lifted_error (F : Matrix R R ℤ[X]) (hc : ∀ i k, CoeffBound (F i k) D (exp B))
    (β : R → ℝ) (z : R → ℤ) (hz : ∀ i, |(z i:ℝ)| ≤ exp (629*T/1024))
    (he : ∀ i, |∑ l, atE (F i l)*(z l:ℝ)| ≤ exp (β i*T))
    (τ : Fin (J+D) × R → (Fin J × R) ⊕ (Fin (J+D) × R)) (i : Fin (J+D) × R) :
    |∑ l, (fillRows (lifted J D F) τ i l:ℝ) * (exp 1 ^ l.1.val * z l.2)| ≤
      exp (liftWeight β τ i*T + Fintype.card (Fin (J+D) × R)) := by
  let U := Fintype.card (Fin (J+D) × R)
  have hr := Fintype.card_pos_iff.mpr (show Nonempty R from ⟨i.2⟩)
  have hu : J+D ≤ U := by rw [show U = _ from Fintype.card_prod _ _,Fintype.card_fin]; exact Nat.le_mul_of_pos_right _ hr
  have hp (j : ℕ) (hj : j ≤ J+D) (b x : ℝ) (hx : |x| ≤ exp (b*T)) :
      |exp 1 ^ j * x| ≤ exp (b*T+U) := by
    rw [abs_mul,abs_pow,abs_of_pos (exp_pos _),← exp_nat_mul,mul_one,add_comm,exp_add]
    exact mul_le_mul (exp_le_exp.mpr (by exact_mod_cast hj.trans hu)) hx (abs_nonneg _) (exp_pos _).le
  unfold fillRows liftWeight
  simp only [Matrix.of_apply]
  cases τ i with
  | inl k =>
    rw [Sum.elim_inl,Sum.elim_inl,lift_product F hc]
    exact hp k.1.val (by omega) _ _ (he k.2)
  | inr k =>
    simp only [Sum.elim_inr,Pi.single_apply,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,
      one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    exact hp k.1.val k.1.isLt.le _ _ (by rw [div_mul_eq_mul_div]; exact hz k.2)

end EBlocks
