module
public import EBlocks.Pivot
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Real
open scoped Classical
variable {ι : Type}

def AffineSize (p : ℤ[X]) (B : ℝ) : Prop :=
  ∃ a b : ℤ, p = C a + C b * X ∧ |(a:ℝ)| ≤ B ∧ |(b:ℝ)| ≤ B

def CoeffBound (p : ℤ[X]) (n : ℕ) (L : ℝ) : Prop :=
  p.natDegree ≤ n ∧ ∀ i, |(p.coeff i:ℝ)| ≤ L

theorem affine_product (s : Finset ι) (p : ι → ℤ[X]) {B : ℝ} (hb : 0 ≤ B)
    (hp : ∀ i, AffineSize (p i) B) :
    CoeffBound (∏ i ∈ s, p i) s.card ((2*B)^s.card) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty,card_empty,pow_zero,CoeffBound,natDegree_one,le_refl,true_and]
    intro i; simp [Polynomial.coeff_one]; split <;> norm_num
  | @insert x s hx ih =>
    let q := ∏ i ∈ s, p i
    obtain ⟨a,b,he,ha,hb'⟩ := hp x
    rw [prod_insert hx,he,card_insert_of_notMem hx,add_mul,mul_right_comm (C b)]
    change CoeffBound (C a*q + C b*q*X) (s.card+1) _
    constructor
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      cases i with
      | zero => omega
      | succ i =>
        rw [coeff_add,coeff_mul_X,coeff_C_mul,coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (show q.natDegree < i+1 by exact lt_of_le_of_lt ih.1 (by omega)),
          coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by exact lt_of_le_of_lt ih.1 (by omega))]
        ring
    · intro i
      have bound (c : ℤ) (hc : |(c:ℝ)| ≤ B) (m : ℕ) :
          |((C c*q).coeff m:ℝ)| ≤ B*(2*B)^s.card := by
        rw [coeff_C_mul,Int.cast_mul,abs_mul]
        exact mul_le_mul hc (ih.2 m) (abs_nonneg _) hb
      have hX : |((C b*q*X).coeff i:ℝ)| ≤ B*(2*B)^s.card := by
        cases i with
        | zero => rw [coeff_mul_X_zero,Int.cast_zero,abs_zero]; positivity
        | succ m => rw [coeff_mul_X]; exact bound b hb' m
      rw [coeff_add,Int.cast_add]
      apply (abs_add_le _ _).trans
      apply (add_le_add (bound a ha i) hX).trans
      rw [pow_succ]
      exact le_of_eq (by ring)

theorem minor_cost {N m : ℕ} {H : ℝ} (hn : 100 ≤ N) (hm : m ≤ N) (hh : 1 ≤ H) :
    (m.factorial:ℝ) * (2*(exp H+N+3))^m ≤ exp ((N:ℝ)^2*H) := by
  have h : (100:ℝ) ≤ N := by exact_mod_cast hn
  have hm' : (m:ℝ) ≤ N := by exact_mod_cast hm
  have he : (N:ℝ) + 3 ≤ exp (N/4) := by
    have h₁ := add_one_le_exp ((N:ℝ)/8)
    rw [show (N:ℝ)/4 = N/8 + N/8 by ring,exp_add]
    nlinarith [sq_le_sq₀ (by positivity) (exp_pos _).le |>.mpr h₁]
  have hf : (m.factorial:ℝ) ≤ exp (N/4)^m :=
    le_trans (by exact_mod_cast Nat.factorial_le_pow m : (m.factorial:ℝ) ≤ (m:ℝ)^m)
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hg : 2*(exp H+N+3) ≤ exp (2+H+N/4) := by
    rw [exp_add,exp_add]
    have h₁ := one_le_exp (show 0 ≤ H by linarith)
    have h₂ : 4 ≤ exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]; nlinarith [add_one_le_exp 1]
    have ha := mul_le_mul_of_nonneg_left he (exp_pos H).le
    nlinarith [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ exp H * exp (N/4) by positivity)]
  apply (mul_le_mul hf (pow_le_pow_left₀ (by positivity) hg m) (by positivity) (by positivity)).trans
  rw [← mul_pow,← exp_add,← exp_nat_mul,exp_le_exp,pow_two,mul_assoc]
  apply mul_le_mul hm' _ (by linarith) (by positivity)
  nlinarith

end EBlocks
