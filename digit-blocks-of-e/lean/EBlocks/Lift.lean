module
public import EBlocks.Reduction
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical

variable {R : Type} [Fintype R] {J D : ℕ} {B : ℝ}

def lifted (J D : ℕ) (F : Matrix R R ℤ[X]) (i : Fin J × R) (l : Fin (J+D) × R) : ℤ :=
  (X ^ i.1.val * F i.2 l.2).coeff l.1.val

theorem powers_free (c : Fin J → ℚ) (hc : ∑ j : Fin J, (c j:ℝ) * exp 1 ^ j.val = 0) :
    ∀ j, c j = 0 := by
  let p : ℚ[X] := ∑ j : Fin J, C (c j) * X ^ j.val
  have he : aeval (exp 1) p = 0 := by
    simpa [p] using hc
  have hz := transcendental_iff.mp e_transcendental p he
  intro j
  have h := congrArg (fun q : ℚ[X] => q.coeff j.val) hz
  simpa [p,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj] using h

omit [Fintype R] in
theorem lift_size (F : Matrix R R ℤ[X]) (hc : ∀ i k, CoeffBound (F i k) D (exp B))
    (i : Fin J × R) (l : Fin (J+D) × R) :
    |(lifted J D F i l:ℝ)| ≤ exp B := by
  rw [lifted,coeff_X_pow_mul']
  split
  · exact (hc _ _).2 _
  · rw [Int.cast_zero,abs_zero]; exact (exp_pos _).le

omit [Fintype R] in
theorem lift_eval (F : Matrix R R ℤ[X]) (hc : ∀ i k, CoeffBound (F i k) D (exp B))
    (i : Fin J × R) (k : R) :
    ∑ j : Fin (J+D), (lifted J D F i (j,k):ℝ) * exp 1 ^ j.val =
      exp 1 ^ i.1.val * atE (F i.2 k) := by
  have hd : (X ^ i.1.val * F i.2 k).natDegree < J+D := by
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X_pow]
    exact Nat.add_lt_add_of_lt_of_le i.1.isLt (hc _ _).1
  have h := aeval_eq_sum_range' hd (exp 1)
  rw [map_mul,map_pow,aeval_X,← Fin.sum_univ_eq_sum_range] at h
  simp_rw [zsmul_eq_mul] at h
  exact h.symm

theorem lift_product (F : Matrix R R ℤ[X]) (hc : ∀ i k, CoeffBound (F i k) D (exp B))
    (z : R → ℤ) (i : Fin J × R) :
    ∑ l : Fin (J+D) × R, (lifted J D F i l:ℝ) * (exp 1 ^ l.1.val * z l.2) =
      exp 1 ^ i.1.val * ∑ k, atE (F i.2 k) * (z k:ℝ) := by
  rw [Fintype.sum_prod_type,sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [← mul_assoc,← Finset.sum_mul,lift_eval F hc]

theorem lift_independent (J : ℕ) (F : Matrix R R ℤ[X]) (hd : F.det ≠ 0)
    (hc : ∀ i k, CoeffBound (F i k) D (exp B)) :
    LinearIndependent ℚ (fun i l => (lifted J D F i l:ℚ)) := by
  have hz : Transcendental ℤ (exp 1) :=
    fun h => e_transcendental ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mp h)
  have hdet : (F.map atE).det ≠ 0 := by
    change (atE.mapMatrix F).det ≠ 0
    rw [← RingHom.map_det]
    exact fun h => hd (transcendental_iff.mp hz _ h)
  have hi := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  apply Fintype.linearIndependent_iff.mpr
  intro c he
  let r (i : R) : ℝ := ∑ j : Fin J, (c (j,i):ℝ) * exp 1 ^ j.val
  have h (l : Fin (J+D) × R) : ∑ i, (c i:ℝ) * (lifted J D F i l:ℝ) = 0 := by
    have hu := congrFun he l
    simp [Finset.sum_apply] at hu
    exact_mod_cast hu
  have hlin : ∑ i, r i • (F.map atE).row i = 0 := by
    ext k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.row_apply,
      Matrix.map_apply,Pi.zero_apply,r,Finset.sum_mul,mul_assoc]
    rw [sum_comm]
    have hx : ∑ i, (c i:ℝ) * (∑ j : Fin (J+D), (lifted J D F i (j,k):ℝ) * exp 1 ^ j.val) = 0 := by
      simp only [Finset.mul_sum,← mul_assoc]
      rw [sum_comm]
      simp_rw [← sum_mul,h,zero_mul,sum_const_zero]
    simp_rw [lift_eval F hc] at hx
    rwa [Fintype.sum_prod_type] at hx
  rintro ⟨j,i⟩
  exact powers_free (fun l => c (l,i)) (Fintype.linearIndependent_iff.mp hi r hlin i) j

end EBlocks
