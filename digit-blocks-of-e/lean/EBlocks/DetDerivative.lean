module
public import EBlocks.Multiplicity
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ρ : Type} [Fintype ρ]

theorem det_diff (P : Matrix ρ ρ ℚ[X]) :
    derivative P.det = ∑ j, (P.updateCol j (fun i => derivative (P i j))).det := by
  simp only [det_apply', map_sum, derivative_mul, derivative_intCast, zero_mul, zero_add,
    derivative_prod_finset, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← prod_erase_mul _ _ (mem_univ j)]
  simp only [updateCol_apply, ite_true]
  congr 1
  exact prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]

theorem det_shift (P A : Matrix ρ ρ ℚ[X]) :
    ∑ j, (P.updateCol j (A *ᵥ (fun i => P i j))).det = A.trace * P.det := by
  simp only [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec]
  change (P.adjugate * A * P).trace = _
  rw [trace_mul_cycle, mul_adjugate, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul, mul_comm]

theorem det_connection (P A : Matrix ρ ρ ℚ[X]) :
    derivative P.det = ∑ j, (P.updateCol j ((fun i => derivative (P i j)) +
      A *ᵥ (fun i => P i j))).det - A.trace * P.det := by
  simp only [det_updateCol_add, sum_add_distrib, det_shift, det_diff, add_sub_cancel_right]

end EBlocks
