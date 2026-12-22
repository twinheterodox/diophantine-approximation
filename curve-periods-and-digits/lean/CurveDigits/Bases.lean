module
public import CurveDigits.Series
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter IntermediateField CurveDigits.Frame
open scoped Classical
variable {ι : Type} [Fintype ι] {F : Periods}

theorem independent_bases (ar : Arithmetic F) (fac : Factors) (h : ContainsAlgebraics F)
    (chen : IndependentSeries) (b : ι → ℕ) (x : ι → ℝ) (hb : ∀ i, 2 ≤ b i)
    (mult : Independent (fun i => (b i : ℚ))) (hi : ∀ i, Irrational (x i))
    (hl : ∀ i, LinearWord (b i) (x i)) :
    AlgebraicIndependent F (fun i => (x i : ℂ)) := by
  have d := linear_disjoint ar fac
  have m (i : ι) : (x i : ℂ) ∈ adjoin ℚ (generators LinearWord) :=
    subset_adjoin _ _ ⟨x i,rfl,b i,hb i,hl i⟩
  apply lift_independence d _ m
  apply chen ι (fun i => (b i : ℚ)⁻¹) (fun i => coefficients (b i) (x i)) x _
    _ (fun i => finite_alphabet (hb i) _) (fun i => series_count (hl i))
    (fun i => series_limit (hb i) _) (fun i => irrational_trans h d (m i) (hi i))
  · intro e eq
    apply mult e
    simpa only [inv_zpow, prod_inv_distrib,inv_eq_one] using eq
  intro i
  have hn := hb i
  exact ⟨inv_ne_zero (by positivity), by
    rw [Rat.cast_inv,Rat.cast_natCast,abs_of_pos (invBase hn).1]
    exact (invBase hn).2⟩

theorem with_pi (ar : Arithmetic F) (fac : Factors) (h : ContainsAlgebraics F)
    (chen : IndependentSeries) (hp : (Real.pi : ℂ) ∈ F) (tp : Transcendental ℚ (Real.pi : ℂ))
    (b : ι → ℕ) (x : ι → ℝ) (hb : ∀ i, 2 ≤ b i)
    (mult : Independent (fun i => (b i : ℚ))) (hi : ∀ i, Irrational (x i))
    (hl : ∀ i, LinearWord (b i) (x i)) :
    AlgebraicIndependent ℚ (Sum.elim (fun i => (x i : ℂ)) (fun _ : Unit => (Real.pi : ℂ))) := by
  have a : AlgebraicIndependent ℚ (fun _ : Unit => (Real.pi : ℂ)) :=
    algebraicIndependent_unique_type_iff.mpr tp
  apply a.sumElim_of_tower _ (independent_bases ar fac h chen b x hb mult hi hl)
  rintro _ ⟨_,rfl⟩
  exact ⟨⟨_,hp⟩,rfl⟩

theorem two_ten : Independent (fun i : Bool => ((if i then 2 else 10 : ℕ) : ℚ)) := by
  intro e he
  simp only [Fintype.prod_bool, ↓reduceIte,Bool.false_eq_true,Nat.cast_ofNat] at he
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have a : padicValRat 5 2 = 0 := by norm_num [padicValRat,padicValInt.eq_zero_iff]
  have b : padicValRat 5 5 = 1 := by simpa using padicValRat.self (p := 5) (by decide)
  have c : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p := 2) (by decide)
  have d : padicValRat 5 10 = 1 := by
    rw [show (10 : ℚ) = 2*5 by norm_num,padicValRat.mul (by norm_num) (by norm_num),a,b,zero_add]
  have h5 := congrArg (padicValRat 5) he
  rw [padicValRat.mul (by positivity) (by positivity),padicValRat.zpow,padicValRat.zpow,a,d,
    padicValRat.one,mul_one,mul_zero,zero_add] at h5
  rw [h5,zpow_zero,mul_one] at he
  have h2 := congrArg (padicValRat 2) he
  rw [padicValRat.zpow,c,padicValRat.one,mul_one] at h2
  exact fun i => by cases i; exact h5; exact h2

theorem binary_decimal (ar : Arithmetic F) (fac : Factors) (h : ContainsAlgebraics F)
    (chen : IndependentSeries) (hp : (Real.pi : ℂ) ∈ F) (tp : Transcendental ℚ (Real.pi : ℂ))
    (x y : ℝ) (hx : Irrational x) (hy : Irrational y)
    (lx : LinearWord 2 x) (ly : LinearWord 10 y) :
    AlgebraicIndependent ℚ (Sum.elim (fun i : Bool => ((if i then x else y : ℝ) : ℂ))
      (fun _ : Unit => (Real.pi : ℂ))) :=
  with_pi ar fac h chen hp tp (fun i : Bool => if i then 2 else 10) (fun i => if i then x else y)
    (by decide) two_ten (fun i => by cases i; exact hy; exact hx)
    (fun i => by cases i; exact ly; exact lx)
end CurveDigits
