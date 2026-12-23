module
public import EBlocks.IndependentRows
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Matrix Module Submodule Real
open scoped Classical
variable {ι δ : Type} [Fintype ι] {N : ℕ} {H T D : ℝ}

def counts (S : Finset δ) (f : δ → Option ι) (i : ι) : ℤ :=
  ∑ j ∈ S, if f j = some i then 1 else 0

omit [Fintype ι] in
theorem counts_bound (S : Finset δ) (f : δ → Option ι) (i : ι) :
    |(counts S f i:ℝ)| ≤ S.card := by
  rw [counts,Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  have hb (j : δ) : |((↑(if f j = some i then 1 else 0 : ℤ)):ℝ)| ≤ 1 := by
    split <;> norm_num
  simpa using sum_le_sum (s := S) (fun j _ => hb j)

theorem counts_eval (v : ι → ℝ) (S : Finset δ) (f : δ → Option ι) :
    ∑ i, (counts S f i:ℝ)*v i = ∑ j ∈ S, (f j).elim 0 v := by
  simp only [counts,Int.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  cases he : f j <;> simp [ite_mul]

theorem low_column (v : ι → ℝ) (u : ι) (hh : 1 ≤ H) (hd : D ≤ T)
    (S : Finset δ) (hs : S.card ≤ N) (f : δ → Option ι)
    (he : |(exp 1-2)*v u - ∑ j ∈ S, (f j).elim 0 v| ≤ (S.card+1:ℝ)*exp (-T)) :
    (Pi.single u 1 : ι → ℚ) ∈ admissible v N H D := by
  let c : ι → ℤ := Pi.single u 1
  let a : ι → ℤ := fun i => 2*c i + counts S f i
  have hc (i : ι) : |(c i:ℝ)| ≤ 1 := by
    by_cases h : i = u <;> simp [c,h]
  have hs' : (S.card:ℝ) ≤ N := by exact_mod_cast hs
  refine subset_span ⟨c,⟨a,?_,?_,?_⟩,?_⟩
  · intro i; linarith [hc i,exp_pos H,Nat.cast_nonneg (α := ℝ) N]
  · intro i
    unfold a
    push_cast
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [hc i,counts_bound S f i,exp_pos H]
  · have he' : (∑ i, ((a i:ℝ) - exp 1 * c i)*v i) =
        (∑ j ∈ S, (f j).elim 0 v) - (exp 1-2)*v u := by
      rw [← counts_eval]
      have v₁ : v u = ∑ i, (c i:ℝ)*v i := by simp [c,Pi.single_apply]
      conv => rhs; rhs; rhs; rw [v₁]
      rw [Finset.mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      unfold a
      push_cast
      ring
    rw [he',abs_sub_comm]
    exact he.trans (mul_le_mul (by linarith) (exp_le_exp.mpr (by linarith))
      (exp_pos _).le (by positivity))
  · ext i; simp [c,Pi.single_apply]

theorem high_column (v : ι → ℝ) (u : ι) (hh : 1 ≤ H) (hu : |v u| ≤ exp (-D)) :
    (Pi.single u 1 : ι → ℚ) ∈ admissible v N H D := by
  let c : ι → ℤ := Pi.single u 1
  have hc (i : ι) : |(c i:ℝ)| ≤ exp H := by
    have h : 1 ≤ exp H := Real.one_le_exp (by linarith)
    by_cases he : i = u <;> simp [c,he,h,(exp_pos H).le]
  have hv : |∑ i, (c i:ℝ)*v i| ≤ exp (H-D) := by
    simpa [c,Pi.single_apply] using hu.trans (exp_le_exp.mpr (show -D ≤ H-D by linarith))
  rw [show (Pi.single u 1 : ι → ℚ) = fun i => (c i:ℚ) by ext i; simp [c,Pi.single_apply]]
  exact acceptable_small c hc hv

end EBlocks
