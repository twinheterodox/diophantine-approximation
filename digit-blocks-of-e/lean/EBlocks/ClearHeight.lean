module
public import EBlocks.Denominators
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable (P : ℚ[X][X])

theorem height_data : IntegralData (cleared P) P.natDegree (zBound P) (heightBound P) := by
  let c := fun (m : Fin (P.natDegree+1)) (r : Fin (zBound P+1)) => integerCoeff P m.val r.val
  let a := fun m => ∑ r, (c m r).natAbs
  have ha (m) : (a m:ℝ) ≤ ((∑ i, a i:ℕ):ℝ) := by
    exact_mod_cast (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ m))
  have hA : (heightBound P:ℝ) = 3 ^ zBound P * ((∑ i, a i:ℕ):ℝ) := by
    rw [heightBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨?_,?_,c,?_,clear_expand P⟩
  · rw [cleared, natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (common_pos P).ne'),
      spec,natDegree_map_eq_of_injective evalAtE_inj]
  · intro m
    rw [clear_expand,hA]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ r, (3:ℝ) ^ zBound P * (↑(c m r).natAbs:ℝ) := by
        apply sum_le_sum
        intro r _
        have he : exp 1 ^ r.val ≤ (3:ℝ) ^ zBound P :=
          (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _).trans
            (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ r.isLt))
        rw [abs_mul,abs_of_pos (pow_pos (exp_pos _) _),Nat.cast_natAbs,Int.cast_abs]
        exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
      _ = (3:ℝ) ^ zBound P * (a m:ℝ) := by rw [← Finset.mul_sum]; simp [a]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ha m) (by positivity)
  · intro m r
    rw [hA,← Int.cast_abs,← Nat.cast_natAbs]
    have h : (c m r).natAbs ≤ a m :=
      single_le_sum (f := fun j => (c m j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ r)
    exact (Nat.cast_le.mpr h).trans ((ha m).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))))

theorem cleared_ne (hp : P ≠ 0) : cleared P ≠ 0 := by
  exact mul_ne_zero (C_ne_zero.mpr (common_pos P).ne') ((Polynomial.map_ne_zero_iff evalAtE_inj).mpr hp)

theorem cleared_real {θ : ℝ} (hz : (spec P).IsRoot θ) : (cleared P).IsRoot θ := by
  exact hz.dvd (dvd_mul_left _ _)

theorem cleared_roots {θ : ℝ} (hp : Irreducible P) (hx : Transcendental ℚ θ)
    (hz : (spec P).IsRoot θ) (z : ℂ) (hr : ((cleared P).map (algebraMap ℝ ℂ)).IsRoot z) :
    Transcendental ℚ z := by
  apply spec_roots hp hx hz z
  have hn := (map_ne_zero_iff (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective).mpr (common_pos P).ne'
  rw [cleared,Polynomial.map_mul,map_C,IsRoot,eval_mul,eval_C,mul_eq_zero] at hr
  exact hr.resolve_left hn

end EBlocks
