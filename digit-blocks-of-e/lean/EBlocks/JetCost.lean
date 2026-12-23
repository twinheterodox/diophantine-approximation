module
public import EBlocks.JetHeight
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {U M l m : ℕ} {B T b : ℝ}

theorem vanish_upper (h : ValidWeight b) (hu : 1 ≤ U) :
    vanishing U m b ≤ 2 * orderAt U m := by
  have hw := (units_eq h).2.2
  unfold vanishing orderAt
  nlinarith [Nat.mul_le_mul_right (2*U*m) hw, Nat.mul_le_mul_right m hu]

theorem jet_cost (hu : 513 ≤ U) (hb : 1 ≤ B) (hl : l < 2*M) (L : ℝ) (hp : 0 ≤ L) :
    (U:ℝ) * (exp ((U:ℝ)^2*B) * (M * ((2*(U:ℝ))^l * L))) ≤
      exp (2*(U:ℝ)^2*(B+M)) * L := by
  have hu' : (513:ℝ) ≤ U := by exact_mod_cast hu
  have hl' : (l:ℝ) < 2*(M:ℝ) := by exact_mod_cast hl
  have ht : (U:ℝ)*M ≤ exp ((U:ℝ)*M) := by linarith [add_one_le_exp ((U:ℝ)*M)]
  have hw : (2*(U:ℝ))^l ≤ exp (4*U*M) := by
    apply (pow_le_pow_left₀ (by positivity) (show 2*(U:ℝ) ≤ exp (2*U) by
      linarith [add_one_le_exp (2*U)]) l).trans
    rw [← exp_nat_mul,exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hl'.le (Nat.cast_nonneg (α := ℝ) U)]
  rw [show (U:ℝ) * (exp ((U:ℝ)^2*B) * (M * ((2*(U:ℝ))^l * L))) =
    (U*M * (2*(U:ℝ))^l * exp ((U:ℝ)^2*B))*L by ring]
  apply mul_le_mul_of_nonneg_right _ hp
  apply (mul_le_mul_of_nonneg_right (mul_le_mul ht hw (by positivity) (exp_pos _).le)
    (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  have hr : 5*(U:ℝ) ≤ (U:ℝ)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) M),
    mul_nonneg (sq_nonneg (U:ℝ)) (show 0 ≤ B by linarith),
    mul_nonneg (sq_nonneg (U:ℝ)) (Nat.cast_nonneg (α := ℝ) M)]

theorem cube_equations {G : Matrix ι ι ℤ} {a : ι → ℕ} {β : ι → ℝ}
    (h : PadeData G a β B T) (m K : ℕ)
    (x : Fin (orderAt (Fintype.card ι) m) × ι → Fin K)
    (j : Σ i, Fin (vanishing (Fintype.card ι) m (β i))) :
    ∃ y : ℤ, |(y:ℝ)| ≤ exp (2*(Fintype.card ι:ℝ)^2*(B+orderAt (Fintype.card ι) m)) * K ∧
      (y:ℚ) = vanishMap G a β m (orderAt (Fintype.card ι) m) (cube x) j := by
  obtain ⟨hu,hb,_,_,hg,ha,hw,_⟩ := h
  let c := fun p => ((x p).val:ℤ)
  have hc (p) : |(c p:ℝ)| ≤ K := by
    simp only [c,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact_mod_cast (x p).isLt.le
  refine ⟨eqZ G a c j.1 j.2.val,?_,?_⟩
  · have hl := j.2.isLt.trans_le (vanish_upper (hw _) (by omega))
    exact (eq_height (by omega) hg ha hc _ _).trans (jet_cost hu hb hl _ (by positivity))
  · rw [cast_eqZ]
    simp only [c,Int.cast_natCast]
    rfl

end EBlocks
