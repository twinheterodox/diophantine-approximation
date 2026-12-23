module
public import EBlocks.Wronskian
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ρ : Type} [Fintype ρ]

theorem order_sum {p : ℚ[X]} (_hp : p ≠ 0) :
    rootMultiplicity 0 p + rootMultiplicity 1 p ≤ p.natDegree := by
  rw [← count_roots, ← count_roots]
  refine le_trans ?_ (card_roots' p)
  generalize p.roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    by_cases h : a = 0
    · subst a
      simp
      omega
    · by_cases h' : a = 1
      · subst a
        simp
        omega
      · simp [Ne.symm h, Ne.symm h']
        omega

theorem at_order {p : ℚ[X]} (hp : p ≠ 0) (t : ℚ) :
    eval t (derivative^[rootMultiplicity t p] p) ≠ 0 := by
  rw [eval_iterate_derivative_rootMultiplicity,nsmul_eq_mul]
  exact mul_ne_zero (by positivity) (eval_divByMonic_pow_rootMultiplicity_ne_zero t hp)

theorem order_at_zero {J : ρ → ℕ → ρ → ℚ[X]} (h d : ρ → ℕ)
    (hz : ∀ i j n, n < h i → eval 0 (J j n i) = 0)
    (hd : eval 0 (wronskian J d) ≠ 0) : ∑ i, h i ≤ ∑ i, d i := by
  rw [wronskian, det_apply', eval_finsetSum] at hd
  obtain ⟨σ,_,hs⟩ := exists_ne_zero_of_sum_ne_zero hd
  rw [← Equiv.sum_comp σ h]
  apply sum_le_sum
  intro i _
  by_contra! hi
  rw [eval_mul,← coe_evalRingHom, map_prod,prod_eq_zero (mem_univ i) (hz (σ i) i _ hi), mul_zero] at hs
  contradiction

theorem two_point_bound {J : ρ → ℕ → ρ → ℚ[X]} (A : Matrix ρ ρ ℚ[X])
    (hJ : ∀ j n, J j (n+1) = (fun i => derivative (J j n i)) + A *ᵥ J j n)
    {c : ℚ} (hc : A.trace = C c) (h d : ρ → ℕ)
    (hz : ∀ i j n, n < h i → eval 0 (J j n i) = 0)
    (hd : wronskian J d ≠ 0) :
    ∃ (k : ℕ) (b : ρ → ℕ), k + ∑ i, h i ≤ (wronskian J d).natDegree + ∑ i, d i ∧
      (∀ i, b i ≤ d i+k) ∧ eval 1 (wronskian J b) ≠ 0 := by
  obtain ⟨b,_,hb,he⟩ := wronskian_move A hJ hc 0 _ d (at_order hd 0)
  obtain ⟨b',hb',_,he'⟩ := wronskian_move A hJ hc 1 _ d (at_order hd 1)
  refine ⟨_,b',?_,hb',he'⟩
  have hh := order_at_zero h b hz he
  have := order_sum hd
  omega

end EBlocks
