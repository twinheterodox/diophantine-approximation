module
public import EBlocks.LiftBounds
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {B T : ℝ}

theorem dual_size (C : Matrix ι ι ℤ) (hu : 100 ≤ Fintype.card ι)
    (hb : 1 ≤ B) (hc : ∀ i j, |(C i j:ℝ)| ≤ exp B) (i j : ι) :
    |(C.adjugateᵀ i j:ℝ)| ≤ exp ((Fintype.card ι:ℝ)^2*B) := by
  rw [transpose_apply,adjugate_apply]
  refine minor_bound hu hb le_rfl _ ?_
  intro l k
  rw [updateRow_apply]
  split
  · by_cases h : k = j <;> simp [h,one_le_exp (show 0 ≤ B by linarith),(exp_pos B).le]
  · exact hc l k

theorem dual_pair (C : Matrix ι ι ℤ) (x y : ι → ℝ) :
    ∑ i, (∑ j, (C i j:ℝ)*x j) * (∑ j, (C.adjugateᵀ i j:ℝ)*y j) =
      (C.det:ℝ) * ∑ j, x j*y j := by
  let f := Int.castRingHom ℝ
  change (C.map f *ᵥ x) ⬝ᵥ (C.adjugate.map f)ᵀ *ᵥ y = _
  rw [dotProduct_mulVec,vecMul_transpose, mulVec_mulVec,← Matrix.map_mul,adjugate_mul]
  have he : (C.det • (1 : Matrix ι ι ℤ)).map f = (C.det:ℝ) • (1 : Matrix ι ι ℝ) := by
    ext i j
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Matrix.one_apply]
    split <;> simp [f]
  rw [he,smul_mulVec,one_mulVec,smul_dotProduct]
  rfl

theorem dual_small {U : ℝ} (hu : 513 ≤ U) (hb : 1 ≤ B) (ht : B*exp (U^16) ≤ T) :
    U * exp (U-T/1024) < 1 := by
  have h : U^3 ≤ U^16 := pow_le_pow_right₀ (by linarith) (by decide)
  have h' : 2048*U < T := by
    apply lt_of_lt_of_le _ ((le_mul_of_one_le_left (exp_pos _).le hb).trans ht)
    have hh : 2048 < U^2 := by nlinarith
    linarith [add_one_le_exp (U^16),mul_lt_mul_of_pos_right hh (show 0 < U by linarith)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show U ≤ exp U by linarith [add_one_le_exp U])
    (exp_pos _).le)
  rw [← exp_add,exp_lt_one_iff]
  linarith

end EBlocks
