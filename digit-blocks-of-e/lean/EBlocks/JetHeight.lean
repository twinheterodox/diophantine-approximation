module
public import EBlocks.Siegel
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {M U : ℕ} {B L : ℝ}

def jetZ (a : ι → ℕ) (l : ℕ) (x : Fin M × ι → ℤ) (j : ι) :=
  ∑ q : Fin M, (l.choose q.val:ℤ) * (-(a j:ℤ))^(l-q.val) * x (q,j)

def eqZ (G : Matrix ι ι ℤ) (a : ι → ℕ) (x : Fin M × ι → ℤ) (i : ι) (l : ℕ) :=
  ∑ j, G i j * jetZ a l x j

theorem cast_eqZ (G : Matrix ι ι ℤ) (a : ι → ℕ) (x : Fin M × ι → ℤ) (i : ι) (l : ℕ) :
    (eqZ G a x i l:ℚ) =
      (G.map (Int.castRingHom ℚ)).mulVecLin (jet M a l (fun p => (x p:ℚ))) i := by
  simp [eqZ,jetZ,jet,mulVec,dotProduct]

omit [Fintype ι] in
theorem jet_height {a : ι → ℕ} (hu : 1 ≤ U) (ha : ∀ j, a j < U)
    {x : Fin M × ι → ℤ} (hx : ∀ p, |(x p:ℝ)| ≤ L) (l : ℕ) (j : ι) :
    |(jetZ a l x j:ℝ)| ≤ (M:ℝ) * ((2*(U:ℝ))^l * L) := by
  rw [jetZ,Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  conv_rhs => rw [← nsmul_eq_mul,← Fintype.card_fin M,← card_univ,← sum_const]
  refine sum_le_sum fun q _ => ?_
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_neg,Int.cast_natCast,
    abs_mul,abs_mul,abs_pow,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _),
    mul_pow]
  apply mul_le_mul _ (hx _) (abs_nonneg _) (by positivity)
  exact mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow l q.val)
    ((pow_le_pow_left₀ (by positivity) (by exact_mod_cast (ha j).le : (a j:ℝ) ≤ U) _).trans
      (pow_le_pow_right₀ (by exact_mod_cast hu) (Nat.sub_le l q.val))) (by positivity) (by positivity)

theorem eq_height {G : Matrix ι ι ℤ} {a : ι → ℕ} (hu : 1 ≤ Fintype.card ι)
    (hg : ∀ i j, |(G i j:ℝ)| ≤ exp B) (ha : ∀ j, a j < Fintype.card ι)
    {x : Fin M × ι → ℤ} (hx : ∀ p, |(x p:ℝ)| ≤ L) (i : ι) (l : ℕ) :
    |(eqZ G a x i l:ℝ)| ≤ (Fintype.card ι:ℝ) *
      (exp B * (M * ((2*(Fintype.card ι:ℝ))^l * L))) := by
  rw [eqZ,Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul,← card_univ,← sum_const,card_univ]
  refine sum_le_sum fun j _ => ?_
  rw [Int.cast_mul,abs_mul]
  exact mul_le_mul (hg i j) (jet_height hu ha hx l j) (abs_nonneg _) (exp_pos _).le

end EBlocks
