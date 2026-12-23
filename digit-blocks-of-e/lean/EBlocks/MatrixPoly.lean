module
public import EBlocks.PowerErrors
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {s d L B W N : ℕ} {M : Matrix ι ι ℤ}
  {p : ℝ[X]} {θ T H D : ℝ} {v : ι → ℝ}

def IntegralData (p : ℝ[X]) (s d L : ℕ) : Prop :=
  p.natDegree = s ∧ (∀ m : Fin (s+1), |p.coeff m.val| ≤ L) ∧
    ∃ c : Fin (s+1) → Fin (d+1) → ℤ, (∀ m r, |(c m r:ℝ)| ≤ L) ∧
      ∀ m, p.coeff m.val = ∑ r, exp 1 ^ r.val * (c m r:ℝ)

theorem matrix_expand (M : Matrix ι ι ℤ) (hp : p.natDegree = s) (i j : ι) :
    (aeval (M.map (Int.castRingHom ℝ)) p) i j =
      ∑ m : Fin (s+1), p.coeff m.val * ((M^m.val) i j:ℝ) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp.le),← Fin.sum_univ_eq_sum_range,
    Matrix.sum_apply]
  apply sum_congr rfl
  intro m _
  rw [Matrix.smul_apply,smul_eq_mul,← Matrix.map_pow]
  rfl

theorem matrix_approx (hb : Fintype.card ι*W+(W+1) ≤ B)
    (hm : ∀ i j, |(M i j:ℝ)| ≤ W) (hn : (s+1)*L*B^s ≤ N)
    {S : ℕ → Set ι} (ht : |θ| ≤ 1)
    (hmv : ∀ n < s, ∀ j ∈ S n, ∀ i, M i j ≠ 0 → i ∈ S (n+1))
    (he : ∀ n < s, ∀ j ∈ S n, |∑ i, (M i j:ℝ)*v i - θ*v j| ≤ (W+1:ℝ)*exp (-T))
    (hp : IntegralData p s d L) (hz : p.IsRoot θ) (j : ι) (hj : j ∈ S 0) :
    |∑ i, (aeval (M.map (Int.castRingHom ℝ)) p) i j*v i| ≤ N*exp (-T) := by
  have hr := aeval_eq_sum_range' (Nat.lt_succ_of_le hp.1.le) θ
  rw [show aeval θ p = 0 from by simpa [aeval_def] using hz,← Fin.sum_univ_eq_sum_range] at hr
  simp only [smul_eq_mul] at hr
  have eq : ∑ i, (aeval (M.map (Int.castRingHom ℝ)) p) i j*v i =
      ∑ m : Fin (s+1), p.coeff m.val*((∑ i, ((M^m.val) i j:ℝ)*v i)-θ^m.val*v j) := by
    simp only [matrix_expand M hp.1,sum_mul,mul_sub,mul_sum,sum_sub_distrib,← mul_assoc]
    rw [sum_comm,← sum_mul,← hr,zero_mul,sub_zero]
  rw [eq]
  apply (abs_sum_le_sum_abs _ _).trans
  have h (m : Fin (s+1)) :
      |p.coeff m.val*((∑ i, ((M^m.val) i j:ℝ)*v i)-θ^m.val*v j)| ≤ L*((B:ℝ)^s*exp (-T)) := by
    rw [abs_mul]
    apply mul_le_mul (hp.2.1 m) _ (abs_nonneg _) (by positivity)
    refine (power_error hb hm ht hmv he m.val 0 (by omega) j hj).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by exact_mod_cast (show 1 ≤ B by omega)) (by omega)) (exp_pos _).le
  apply (sum_le_sum (s := univ) (fun m _ => h m)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (exp_pos _).le

theorem matrix_useful (hb : Fintype.card ι*W+(W+1) ≤ B)
    (hm : ∀ i j, |(M i j:ℝ)| ≤ W) (hn : (s+1)*L*B^s ≤ N)
    (hp : IntegralData p s d L) (hh : 1 ≤ H) (hd : D ≤ T) (j : ι)
    (he : |∑ i, (aeval (M.map (Int.castRingHom ℝ)) p) i j*v i| ≤ N*exp (-T)) :
    (fun i => (aeval (M.map (Int.castRingHom ℝ)) p) i j) ∈ useful v d N H D := by
  obtain ⟨hs,_,c,hc,hp'⟩ := hp
  let a := fun r i => ∑ m : Fin (s+1), c m r * (M^m.val) i j
  have hx : (fun i => (aeval (M.map (Int.castRingHom ℝ)) p) i j) =
      fun i => ∑ r, exp 1 ^ r.val * (a r i:ℝ) := by
    ext i
    simp only [matrix_expand M hs,hp',a,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [hx]
  apply useful_int
  · intro r i
    unfold a
    rw [Int.cast_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    have h (m : Fin (s+1)) : |((c m r * (M^m.val) i j:ℤ):ℝ)| ≤ L*(B:ℝ)^s := by
      rw [Int.cast_mul,abs_mul]
      exact mul_le_mul (hc m r) ((power_size hb hm _ i j).trans
        (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ B by omega)) (by omega)))
        (abs_nonneg _) (by positivity)
    apply (sum_le_sum (s := univ) (fun m _ => h m)).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    exact le_trans (by exact_mod_cast hn : _ ≤ (N:ℝ)) (by linarith [exp_pos H])
  · simp_rw [← congrFun hx]
    exact he.trans (mul_le_mul (by linarith) (exp_le_exp.mpr (by linarith))
      (exp_pos _).le (by positivity))

end EBlocks
