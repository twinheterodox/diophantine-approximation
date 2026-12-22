module
public import CurveDigits.Infinite
@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter IntermediateField CurveDigits.Frame MvPolynomial
open scoped Classical
variable {F K : Periods} {ι : Type}

def ContainsAlgebraics (F : Periods) := ∀ z : ℂ, IsAlgebraic ℚ z → z ∈ F

theorem irrational_trans (h : ContainsAlgebraics F) (d : F.LinearDisjoint K)
    {x : ℝ} (hx : (x : ℂ) ∈ K) (hi : Irrational x) : Transcendental ℚ (x : ℂ) := by
  intro alg
  have mem : (x : ℂ) ∈ F ⊓ K := ⟨h _ alg,hx⟩
  rw [d.inf_eq_bot] at mem
  obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp mem
  apply hi
  refine ⟨q,Complex.ofReal_injective ?_⟩
  simpa using hq

theorem lift_independence (d : F.LinearDisjoint K) (x : ι → ℂ)
    (hx : ∀ i, x i ∈ K) (hi : AlgebraicIndependent ℚ x) : AlgebraicIndependent F x := by
  let m (e : ι →₀ ℕ) := e.prod (fun i k => x i ^ k)
  have mem (e : ι →₀ ℕ) : m e ∈ K :=
    K.prod_mem fun i _ => K.pow_mem (hx i) (e i)
  let v := fun e => (⟨m e,mem e⟩ : K)
  have li : LinearIndependent ℚ v := by
    apply LinearIndependent.of_comp K.val.toLinearMap
    change LinearIndependent ℚ m
    have l := (basisMonomials ι ℚ).linearIndependent.map'
      (aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp hi))
    simpa [m, coe_basisMonomials, Function.comp_def, aeval_monomial] using l
  have lift : LinearIndependent F m := d.linearIndependent_right li
  let b := basisMonomials ι F
  let f := (aeval x : MvPolynomial ι F →ₐ[F] ℂ).toLinearMap
  have hl : LinearIndependent F (f ∘ b) := by
    simpa [m,b,f,coe_basisMonomials,Function.comp_def,aeval_monomial] using lift
  rw [linearIndependent_iff_injective_finsuppLinearCombination] at hl
  have eq : Finsupp.linearCombination F (f ∘ b) = f.comp (Finsupp.linearCombination F b) := by
    ext
    simp
  rw [eq] at hl
  rw [algebraicIndependent_iff_injective_aeval]
  intro p q he
  apply b.repr.injective
  apply hl
  simpa only [LinearMap.comp_apply,b.linearCombination_repr] using (show f p = f q from he)

theorem overPeriods (h : ContainsAlgebraics F) (d : F.LinearDisjoint K)
    {x : ℝ} (hx : (x : ℂ) ∈ K) (hi : Irrational x) : Transcendental F (x : ℂ) :=
  algebraicIndependent_unique_type_iff.mp (lift_independence d (fun _ : Unit => (x : ℂ))
    (fun _ => hx) (algebraicIndependent_unique_type_iff.mpr (irrational_trans h d hx hi)))
end CurveDigits
