module
public import EBlocks.DetDerivative
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ρ : Type} [Fintype ρ]

def wronskian (J : ρ → ℕ → ρ → ℚ[X]) (d : ρ → ℕ) : ℚ[X] :=
  (Matrix.of fun i j => J j (d j) i).det

theorem wronskian_step {J : ρ → ℕ → ρ → ℚ[X]} (A : Matrix ρ ρ ℚ[X])
    (hJ : ∀ j n, J j (n+1) = (fun i => derivative (J j n i)) + A *ᵥ J j n)
    (d : ρ → ℕ) :
    derivative (wronskian J d) =
      ∑ j, wronskian J (Function.update d j (d j+1)) - A.trace * wronskian J d := by
  unfold wronskian
  rw [det_connection _ A]
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  ext i k
  by_cases h : k = j
  · subst k
    simp [hJ]
  · simp [h]

theorem wronskian_move {J : ρ → ℕ → ρ → ℚ[X]} (A : Matrix ρ ρ ℚ[X])
    (hJ : ∀ j n, J j (n+1) = (fun i => derivative (J j n i)) + A *ᵥ J j n)
    {c : ℚ} (hc : A.trace = C c) (t : ℚ) (k : ℕ) (d : ρ → ℕ)
    (hk : eval t (derivative^[k] (wronskian J d)) ≠ 0) :
    ∃ b : ρ → ℕ, (∀ i, b i ≤ d i+k) ∧ ∑ i, b i ≤ ∑ i, d i + k ∧
      eval t (wronskian J b) ≠ 0 := by
  induction k generalizing d with
  | zero => exact ⟨d,fun _ => le_rfl,le_rfl,hk⟩
  | succ k ih =>
    by_cases h : eval t (derivative^[k] (wronskian J d)) ≠ 0
    · obtain ⟨b,hb,hs,he⟩ := ih d h
      exact ⟨b,fun i => Nat.le.step (hb i),Nat.le.step hs,he⟩
    rw [Function.iterate_succ_apply, wronskian_step A hJ, hc, iterate_derivative_sub,
      iterate_derivative_sum, iterate_derivative_C_mul, eval_sub, eval_mul, not_ne_iff.mp h,
      mul_zero, sub_zero, eval_finsetSum] at hk
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hk
    obtain ⟨b,hb,hs,he⟩ := ih _ hj
    refine ⟨b,fun i => (hb i).trans ?_,?_,he⟩
    · by_cases hij : i = j <;> simp [hij]; omega
    · rw [← sum_erase_add _ (Function.update d j (d j+1)) (mem_univ j), Function.update_self] at hs
      rw [← sum_erase_add _ d (mem_univ j)]
      have heq : ∑ i ∈ univ.erase j, Function.update d j (d j+1) i =
          ∑ i ∈ univ.erase j, d i := sum_congr rfl fun i hi =>
        Function.update_of_ne (mem_erase.mp hi).1 _ _
      rw [heq] at hs
      omega

end EBlocks
