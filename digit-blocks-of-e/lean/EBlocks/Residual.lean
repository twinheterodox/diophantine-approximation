module
public import EBlocks.Survival
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module Submodule Real
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem residual_bound {N : ℕ} {H T : ℝ} (hn : 100 ≤ N) (hh : 1 ≤ H)
    (hk : Fintype.card κ ≤ N) (c : κ → ℤ) (x : κ → ℝ) (d : ℤ) (y : ℝ)
    (hd : |(d:ℝ)| ≤ exp ((N:ℝ)^2*H)) (hy : |y| ≤ exp (H-T))
    (hc : ∀ i, |(c i:ℝ)| ≤ exp ((N:ℝ)^2*H)) (hx : ∀ i, |x i| ≤ exp (H-T)) :
    |(d:ℝ)*y - ∑ i, (c i:ℝ)*x i| ≤ exp (3*(N:ℝ)^2*H-T) := by
  have hnr : (100:ℝ) ≤ N := by exact_mod_cast hn
  have hn2 : 1 ≤ (N:ℝ)^2 := by nlinarith
  have h₁ : |(d:ℝ)*y| ≤ exp (2*(N:ℝ)^2*H-T) := by
    rw [abs_mul]
    apply (mul_le_mul hd hy (abs_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    nlinarith
  apply (abs_sub _ _).trans
  apply (add_le_add h₁ (combination_bound hn hh hk c x hc hx)).trans
  rw [← two_mul]
  have he : 2 ≤ exp ((N:ℝ)^2*H) := by nlinarith [add_one_le_exp ((N:ℝ)^2*H)]
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
  rw [← exp_add]
  exact le_of_eq (by ring_nf)

theorem residual_small {N : ℕ} {H T : ℝ} (hn : 100 ≤ N) (hh : 1 ≤ H)
    (hk : Fintype.card κ ≤ N) (v : ι → ℝ) (a : κ → ι → ℤ) (b : ι → ℤ)
    (ha : ∀ i, SmallVector v T H (a i)) (hb : SmallVector v T H b)
    (c : κ → ℤ) (d : ℤ) (hd : |(d:ℝ)| ≤ exp ((N:ℝ)^2*H))
    (hc : ∀ i, |(c i:ℝ)| ≤ exp ((N:ℝ)^2*H)) :
    SmallVector v T (3*(N:ℝ)^2*H) (fun j => d*b j - ∑ i, c i * a i j) := by
  constructor
  · intro j
    simpa using residual_bound (T := 0) hn hh hk c (fun i => (a i j:ℝ)) d (b j)
      hd (by simpa using hb.1 j) hc (fun i => by simpa using (ha i).1 j)
  · have hsum : (∑ j, ((↑(d*b j - ∑ i, c i * a i j):ℝ) * v j)) =
        (d:ℝ)*(∑ j, (b j:ℝ)*v j) - ∑ i, (c i:ℝ)*(∑ j, (a i j:ℝ)*v j) := by
      simp only [Int.cast_sub,Int.cast_sum,Int.cast_mul,sub_mul,sum_sub_distrib,
        Finset.mul_sum,Finset.sum_mul, mul_assoc]
      rw [sum_comm (s := (univ : Finset ι)) (t := (univ : Finset κ))]
    rw [hsum]
    exact residual_bound hn hh hk c _ d _ hd hb.2 hc (fun i => (ha i).2)

end EBlocks
