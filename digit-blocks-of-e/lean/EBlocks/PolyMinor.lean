module
public import EBlocks.PolyProduct
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Real Matrix
open scoped Classical

variable {κ : Type} [Fintype κ] {N : ℕ} {H : ℝ}

theorem affine_minor (hn : 100 ≤ N) (hh : 1 ≤ H) (hk : Fintype.card κ ≤ N)
    (A : Matrix κ κ ℤ[X]) (ha : ∀ i j, AffineSize (A i j) (exp H+N+3)) :
    CoeffBound A.det N (exp ((N:ℝ)^2*H)) := by
  let B := exp H+(N:ℝ)+3
  have hp (σ : Equiv.Perm κ) :
      CoeffBound (∏ i, A (σ i) i) (Fintype.card κ) ((2*B)^Fintype.card κ) := by
    simpa using affine_product univ (fun i => A (σ i) i) (show 0 ≤ B by unfold B; positivity)
      (fun i => ha (σ i) i)
  have hs (σ : Equiv.Perm κ) : ((Equiv.Perm.sign σ : ℤ) : ℤ[X]) = C (Equiv.Perm.sign σ : ℤ) :=
    (map_intCast (C : ℤ →+* ℤ[X]) (Equiv.Perm.sign σ : ℤ)).symm
  rw [det_apply']
  simp_rw [hs]
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [finsetSum_coeff]
    apply sum_eq_zero
    intro σ _
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ((hp σ).1.trans hk) hi),
      mul_zero]
  · intro i
    rw [finsetSum_coeff,Int.cast_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (minor_cost hn hk hh)
    have he (σ : Equiv.Perm κ) :
        |(((C (Equiv.Perm.sign σ : ℤ) * ∏ j, A (σ j) j).coeff i):ℝ)| ≤ (2*B)^Fintype.card κ := by
      rw [coeff_C_mul,Int.cast_mul,abs_mul,abs_unit_intCast,one_mul]
      exact (hp σ).2 i
    simpa [Fintype.card_perm,B] using sum_le_sum (s := univ) (fun σ _ => he σ)

theorem eval_cost (hn : 100 ≤ N) (hh : 1 ≤ H)
    {p : ℤ[X]} (hp : CoeffBound p N (exp ((N:ℝ)^2*H))) :
    |aeval (exp 1) p| ≤ exp (2*(N:ℝ)^2*H) := by
  have h : (100:ℝ) ≤ N := by exact_mod_cast hn
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp.1)]
  apply (abs_sum_le_sum_abs _ _).trans
  have hb (i : ℕ) (hi : i ∈ range (N+1)) :
      |p.coeff i • exp 1 ^ i| ≤ exp ((N:ℝ)^2*H) * exp N := by
    rw [zsmul_eq_mul,abs_mul,abs_pow,abs_of_pos (exp_pos _),← exp_nat_mul,mul_one]
    exact mul_le_mul (hp.2 i) (exp_le_exp.mpr (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)))
      (exp_pos _).le (exp_pos _).le
  apply (sum_le_sum hb).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity)).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (N:ℝ))]

end EBlocks
