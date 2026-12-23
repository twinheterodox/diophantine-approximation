module
public import EBlocks.NextC
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {M : ℕ}

theorem exp_series (z : ℝ) : HasSum (fun n : ℕ => z^n/n.factorial) (exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp z

theorem one_term (q : ℕ) (x z : ℝ) :
    HasSum (fun l : ℕ => (l.choose q:ℝ)*z^(l-q)*x/l.factorial) (exp z * (x/q.factorial)) := by
  rw [← hasSum_nat_add_iff' q]
  have he : ∑ l ∈ Finset.range q, (l.choose q:ℝ)*z^(l-q)*x/l.factorial = 0 := by
    exact sum_eq_zero fun l hl => by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hl)]
  rw [he,sub_zero]
  apply ((exp_series z).mul_right (x/q.factorial)).congr_fun
  intro n
  rw [Nat.cast_choose ℝ (by omega : q ≤ n + q),Nat.add_sub_cancel]
  field_simp

def evaluated (x : Fin M × ι → ℤ) (j : ι) : ℤ :=
  ∑ q : Fin M, ((M.factorial / q.val.factorial : ℕ):ℤ) * x (q,j)

omit [Fintype ι] in
theorem jet_series (a : ι → ℕ) (x : Fin M × ι → ℤ) (j : ι) :
    HasSum (fun l : ℕ => (M.factorial:ℝ)*(jetZ a l x j:ℝ)/l.factorial)
      (exp (-(a j:ℝ)) * evaluated x j) := by
  have he : (evaluated x j:ℝ) = ∑ q : Fin M, ((M.factorial:ℝ)*x (q,j))/q.val.factorial := by
    rw [evaluated,Int.cast_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [Int.cast_mul,Int.cast_natCast,Nat.cast_div (Nat.factorial_dvd_factorial q.isLt.le)
      (by positivity),div_mul_eq_mul_div]
  rw [he,Finset.mul_sum]
  apply (hasSum_sum (s := univ) fun (q : Fin M) _ =>
    one_term q.val ((M.factorial:ℝ)*x (q,j)) (-(a j:ℝ))).congr_fun
  intro n
  rw [jetZ,Int.cast_sum,Finset.mul_sum,Finset.sum_div]
  refine sum_congr rfl fun q _ => ?_
  push_cast
  ring

theorem eq_series (G : Matrix ι ι ℤ) (a : ι → ℕ) (x : Fin M × ι → ℤ) (i : ι) :
    HasSum (fun l : ℕ => (M.factorial:ℝ)*(eqZ G a x i l:ℝ)/l.factorial)
      (∑ j, (G i j:ℝ) * (exp (-(a j:ℝ)) * evaluated x j)) := by
  apply (hasSum_sum (s := univ) fun j _ => (jet_series a x j).mul_left (G i j:ℝ)).congr_fun
  intro n
  rw [eqZ,Int.cast_sum,Finset.mul_sum,Finset.sum_div]
  refine sum_congr rfl fun q _ => ?_
  push_cast
  ring

end EBlocks
