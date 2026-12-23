module
public import EBlocks.Pencil
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Matrix Module Submodule Real
open scoped Classical

variable {K ι κ α : Type} [Field K] [Fintype ι] [Fintype κ]

omit [Fintype ι] in
theorem basis_indices (a : α → ι → K) :
    ∃ s : Set α, LinearIndependent K (fun i : s => a i) ∧
      span K (Set.range (fun i : s => a i)) = span K (Set.range a) := by
  have ht : LinearIndepOn K a ∅ := linearIndependent_empty_type
  obtain ⟨s,_,_,hs,hi⟩ := exists_linearIndepOn_extension ht (Set.empty_subset Set.univ)
  rw [Set.image_univ, Set.image_eq_range] at hs
  exact ⟨s,hi,le_antisymm (span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩)) (span_le.mpr hs)⟩

theorem pivot_rows (a : κ → ι → K) (h : LinearIndependent K a) :
    ∃ r : κ → ι, (Matrix.of fun i j => a j (r i)).det ≠ 0 := by
  let A : Matrix κ ι K := Matrix.of a
  have hr : A.rank = Fintype.card κ := LinearIndependent.rank_matrix (M := A) h
  obtain ⟨s,hi,hs⟩ := basis_indices Aᵀ.row
  have hc : Fintype.card s = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs,
      ← Matrix.rank_eq_finrank_span_row, Matrix.rank_transpose,hr]
  let e := Fintype.equivOfCardEq hc.symm
  refine ⟨fun i => (e i).val, ?_⟩
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_row_iff_isUnit.mp
  exact hi.comp e e.injective

theorem det_bound (A : Matrix κ κ ℤ) {H : ℝ} (ha : ∀ i j, |(A i j : ℝ)| ≤ exp H) :
    |(A.det : ℝ)| ≤ (Fintype.card κ).factorial * exp H ^ Fintype.card κ := by
  rw [det_apply', Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  have h (σ : Equiv.Perm κ) :
      |(((↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, A (σ i) i : ℤ) : ℝ)| ≤ exp H ^ Fintype.card κ := by
    rw [Int.cast_mul, abs_mul, abs_unit_intCast, one_mul, Int.cast_prod, abs_prod]
    simpa using Finset.prod_le_prod₀ (s := univ) (f := fun i => |(A (σ i) i : ℝ)|)
      (g := fun _ => exp H) (fun _ _ => abs_nonneg _) (fun i _ => ha (σ i) i)
  simpa [Fintype.card_perm] using sum_le_sum (s := univ) (fun σ _ => h σ)

theorem minor_bound {N : ℕ} {H : ℝ} (hn : 100 ≤ N) (hh : 1 ≤ H)
    (hn' : Fintype.card κ ≤ N) (A : Matrix κ κ ℤ)
    (ha : ∀ i j, |(A i j : ℝ)| ≤ exp H) :
    |(A.det : ℝ)| ≤ exp ((N:ℝ)^2*H) := by
  have hnr : (100:ℝ) ≤ N := by exact_mod_cast hn
  have hc : (Fintype.card κ:ℝ) ≤ N := by exact_mod_cast hn'
  have hf : ((Fintype.card κ).factorial:ℝ) ≤ exp ((Fintype.card κ:ℝ)*(N-1)) := by
    rw [exp_nat_mul]
    have h₁ : (Fintype.card κ:ℝ) ≤ exp (N-1) := by linarith [add_one_le_exp ((N:ℝ)-1)]
    exact le_trans (by exact_mod_cast Nat.factorial_le_pow (Fintype.card κ) :
      ((Fintype.card κ).factorial:ℝ) ≤ (Fintype.card κ:ℝ)^Fintype.card κ)
      (pow_le_pow_left₀ (by positivity) h₁ _)
  apply (det_bound A ha).trans
  apply (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ exp H ^ Fintype.card κ)).trans
  rw [← exp_nat_mul, ← exp_add, exp_le_exp, ← mul_add, pow_two, mul_assoc]
  apply mul_le_mul hc _ (by linarith) (by positivity)
  nlinarith

end EBlocks
