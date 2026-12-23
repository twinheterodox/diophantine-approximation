module
public import EBlocks.LeadingSpace
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι κ R : Type} [Fintype ι] [Fintype κ] [Fintype R] {N : ℕ} {H D : ℝ}

def rationalCols (a : κ → ι → ℤ) : Matrix ι κ ℚ := .of fun i j => (a j i:ℚ)

theorem admissible_basis (v : ι → ℝ) (N : ℕ) (H D : ℝ) :
    ∃ m ≤ Fintype.card ι, ∃ c a : Fin m → ι → ℤ, (∀ j, Acceptable v N H D (c j) (a j)) ∧
      (rationalCols c).rank = finrank ℚ (admissible v N H D) := by
  let G := {c : ι → ℤ | ∃ a, Acceptable v N H D c a}
  let g : G → ι → ℚ := fun j i => (j.val i:ℚ)
  obtain ⟨s,hi,hs⟩ := basis_indices g
  let : Finite s := hi.finite_of_isNoetherian
  let : Fintype s := Fintype.ofFinite s
  let e := (Fintype.equivFin s).symm
  let c : Fin (Fintype.card s) → ι → ℤ := fun i => (e i).val.val
  have hk := hi.fintype_card_le_finrank
  rw [finrank_pi] at hk
  have h (i) : ∃ a, Acceptable v N H D (c i) a := (e i).val.property
  choose a ha using h
  refine ⟨_,hk,c,a,ha,?_⟩
  have he : Set.range (rationalCols c).col = Set.range (fun j : s => g j) :=
    e.surjective.range_comp (fun j : s => g j)
  rw [Matrix.rank_eq_finrank_span_cols,he,hs,admissible,Set.image_eq_range]

theorem cost_sum (hn : 100 ≤ N) (hh : 1 ≤ H) (hk : Fintype.card κ ≤ N)
    (x y : κ → ℝ) (hx : ∀ i, |x i| ≤ exp (2*(N:ℝ)^2*H))
    (hy : ∀ i, |y i| ≤ (N+3:ℝ)*exp (H-D)) :
    |∑ i, x i*y i| ≤ exp (3*(N:ℝ)^2*H-D) := by
  have h : (100:ℝ) ≤ N := by exact_mod_cast hn
  apply (abs_sum_le_sum_abs _ _).trans
  have hb (i : κ) : |x i*y i| ≤ exp (2*(N:ℝ)^2*H) * ((N+3:ℝ)*exp (H-D)) := by
    rw [abs_mul]; exact mul_le_mul (hx i) (hy i) (abs_nonneg _) (exp_pos _).le
  apply (sum_le_sum (s := univ) (fun i _ => hb i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hc : (Fintype.card κ:ℝ) ≤ exp N :=
    (show (Fintype.card κ:ℝ) ≤ N by exact_mod_cast hk).trans (by linarith [add_one_le_exp (N:ℝ)])
  have hd : (N:ℝ)+3 ≤ exp (N+2) := by linarith [add_one_le_exp ((N:ℝ)+2)]
  apply (mul_le_mul hc (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd
    (exp_pos (H-D)).le) (exp_pos _).le) (by positivity) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (N:ℝ)^2-1 by nlinarith)]

def boundedRows (v : ι → ℝ) (μ : R → ι) (N : ℕ) (H D : ℝ) : Set (R → ℝ) :=
  {x | |∑ j, x j * v (μ j)| ≤ exp (3*(N:ℝ)^2*H-D) ∧
    ∃ p : R → ℤ[X], (∀ j, x j = aeval (exp 1) (p j)) ∧
      ∀ j, CoeffBound (p j) N (exp ((N:ℝ)^2*H))}

end EBlocks
