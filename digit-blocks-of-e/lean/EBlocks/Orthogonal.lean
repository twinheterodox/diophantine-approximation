module
public import EBlocks.Dual
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {B T : ℝ}

def DualSmall (G : Matrix ι ι ℤ) (a : ι → ℕ) (β : ι → ℝ) (T : ℝ) (y : ι → ℤ) : Prop :=
  ∀ i, |∑ j, (G i j:ℝ) * (exp (-(a j:ℝ)) * y j)| ≤ exp ((-β i - 1/1024)*T)

theorem dual_orthogonal (C : Matrix ι ι ℤ) (a : ι → ℕ) (β : ι → ℝ) (z y : ι → ℤ)
    (hu : 513 ≤ (Fintype.card ι:ℝ)) (hb : 1 ≤ B) (ht : B*exp ((Fintype.card ι:ℝ)^16) ≤ T)
    (hd : C.det ≠ 0)
    (hz : ∀ i, |∑ j, (C i j:ℝ) * (exp 1 ^ a j * z j)| ≤ exp (β i*T + Fintype.card ι))
    (hy : DualSmall C.adjugateᵀ a β T y) : ∑ i, y i*z i = 0 := by
  let x (j : ι) := exp 1 ^ a j * z j
  let w (j : ι) := exp (-(a j:ℝ)) * y j
  have he : ∀ j, x j*w j = ((y j*z j:ℤ):ℝ) := by
    intro j
    unfold x w
    rw [← exp_nat_mul,mul_one,exp_neg,Int.cast_mul]
    field_simp
  have hp := dual_pair C x w
  simp_rw [he] at hp
  rw [← Int.cast_sum,← Int.cast_mul] at hp
  have h : |((C.det * ∑ i, y i*z i:ℤ):ℝ)| < 1 := by
    rw [← hp]
    refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans ?_) (dual_small hu hb ht)
    rw [← nsmul_eq_mul,← card_univ,← sum_const]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    refine (mul_le_mul (hz i) (hy i) (abs_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp,card_univ]
    linarith
  have hi : |C.det * ∑ i, y i*z i| < 1 := by exact_mod_cast h
  have hzero : C.det * ∑ i, y i*z i = 0 := by rw [abs_lt] at hi; omega
  exact (mul_eq_zero.mp hzero).resolve_left hd

end EBlocks
