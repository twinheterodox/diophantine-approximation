module
public import EBlocks.Invariance
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι ρ : Type} {M : ℕ}

def monF (n : ℕ) : ℚ[X] := C (n.factorial:ℚ)⁻¹ * X^n

theorem monF_succ (n : ℕ) : derivative (monF (n+1)) = monF n := by
  rw [monF,monF,derivative_C_mul_X_pow,Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  congr 2
  field_simp

def polyCol (H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)) (x : Fin M × ι → ℚ) (j : ρ) : ℚ[X] :=
  ∑ q : Fin M, C (H (fun i => x (q,i)) j) * monF q

theorem diff_polyCol (H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)) (x : Fin M × ι → ℚ) (j : ρ) :
    derivative (polyCol H x j) =
      ∑ q : Fin M, (if h : q.val + 1 < M then
        C (H (fun i => x (⟨q.val+1,h⟩,i)) j) * monF q else 0) := by
  let f (q : Fin (M+1)) : ℚ[X] := if h : q.val < M then
    C (H (fun i => x (⟨q.val,h⟩,i)) j) * derivative (monF q) else 0
  have he := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  have h0 : f 0 = 0 := by simp [f,monF]
  have ht : f (Fin.last M) = 0 := by simp [f]
  rw [h0,ht,zero_add,add_zero] at he
  simpa [f,monF_succ,polyCol,derivative_C_mul] using he.symm

theorem polyCol_step [Fintype ρ] (H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)) (a : ι → ℕ)
    {S : Submodule ℚ (ι → ℚ)} {A : Matrix ρ ρ ℚ}
    (hA : ∀ x ∈ S, A *ᵥ H x = H (fun i => -(a i:ℚ) * x i))
    {x : Fin M × ι → ℚ} (hx : coeffIn S x) :
    polyCol H (stepQ M a x) = (fun i => derivative (polyCol H x i)) +
      (A.map C) *ᵥ polyCol H x := by
  funext j
  rw [Pi.add_apply,diff_polyCol]
  simp only [polyCol,mulVec,dotProduct,Matrix.map_apply,mul_sum]
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  simp_rw [← mul_assoc,← map_mul,← sum_mul,← map_sum]
  change _ = _ + C ((A *ᵥ H (fun i => x (q,i))) j) * _
  rw [hA _ (hx q)]
  by_cases h : q.val+1 < M
  · rw [dite_eq_left h,← add_mul,← map_add,← Pi.add_apply,← map_add]
    have he : (fun i => stepQ M a x (q,i)) = (fun i => x (⟨q.val+1,h⟩,i)) + (fun i => -(a i:ℚ)*x (q,i)) := by
      ext i; simp [stepQ,h,sub_eq_add_neg]
    rw [he]
  · simp [stepQ,h]

end EBlocks
