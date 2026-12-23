module
public import EBlocks.Series
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {M h : ℕ} {B L : ℝ}

def columnAt (a : ι → ℕ) (x : Fin M × ι → ℤ) (d : ℕ) :=
  evaluated ((nextC a)^[d] x)

theorem iter_eq (G : Matrix ι ι ℤ) (a : ι → ℕ) (x : Fin M × ι → ℤ) (i : ι) (d n : ℕ) :
    eqZ G a ((nextC a)^[d] x) i n = eqZ G a x i (n+d) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply',show n+d.succ = (n+1)+d by omega,← ih]
    simp only [eqZ,jet_next]

theorem scaled_majorant {f : ℕ → ℝ} {C D y : ℝ} (hp : 0 ≤ C) (hd : 0 ≤ D)
    (hm : 1 ≤ M) (d : ℕ) (hzero : ∀ n < h, f n = 0)
    (hf : ∀ n, |f n| ≤ C * D^n)
    (hs : HasSum (fun n : ℕ => (M.factorial:ℝ)*f (n+d)/n.factorial) y) :
    (M:ℝ)^h * |y| ≤ (M.factorial:ℝ)*C*(D*M)^d * exp (D*M) := by
  have ht := hs.mul_left ((M:ℝ)^h)
  rw [← Real.norm_eq_abs,← Real.norm_of_nonneg (show (0:ℝ) ≤ (M:ℝ)^h by positivity),← norm_mul]
  apply ht.norm_le_of_bounded ((exp_series (D*M)).mul_left ((M.factorial:ℝ)*C*(D*M)^d))
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ (M:ℝ)^h by positivity),
    abs_of_nonneg (show (0:ℝ) ≤ (M.factorial:ℝ) by positivity),
    abs_of_nonneg (show (0:ℝ) ≤ (n.factorial:ℝ) by positivity)]
  by_cases he : n+d < h
  · rw [hzero _ he,abs_zero,mul_zero,zero_div,mul_zero]
    positivity
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast hm : (1:ℝ) ≤ M) (le_of_not_gt he))
    (mul_le_mul_of_nonneg_left (hf _) (by positivity)) (by positivity) (by positivity)).trans
  simp only [pow_add,mul_pow]
  exact le_of_eq (by ring)

theorem eval_bound {G : Matrix ι ι ℤ} {a : ι → ℕ} (hu : 1 ≤ Fintype.card ι)
    (hg : ∀ i j, |(G i j:ℝ)| ≤ exp B) (ha : ∀ j, a j < Fintype.card ι)
    {x : Fin M × ι → ℤ} (hx : ∀ p, |(x p:ℝ)| ≤ exp L) (hm : 1 ≤ M)
    (i : ι) (d : ℕ) (hz : ∀ n < h, eqZ G a x i n = 0) :
    let U := (Fintype.card ι:ℝ)
    (M:ℝ)^h * |∑ j, (G i j:ℝ) * (exp (-(a j:ℝ)) * columnAt a x d j)| ≤
      (M.factorial:ℝ)*(U * exp B * M * exp L)*(2*U*M)^d * exp (2*U*M) := by
  have hs := eq_series G a ((nextC a)^[d] x) i
  simp_rw [iter_eq] at hs
  apply scaled_majorant (f := fun n => (eqZ G a x i n:ℝ)) (by positivity) (by positivity) hm d _ _ hs
  · intro n hn
    simp only [hz _ hn,Int.cast_zero]
  · intro n
    exact (eq_height hu hg ha hx i n).trans_eq (by ring)

end EBlocks
