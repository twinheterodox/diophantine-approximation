module
public import CurveDigits.Integer
public import CurveDigits.Reader
@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter CurveDigits.Frame
open scoped Classical Topology

/-- Field of sequences and ordered monomials, with no reference to periods. -/
def SequenceFields : Prop :=
  ∀ (B : ℕ) (n : ℕ → ℕ), Tendsto n atTop atTop →
    ∃ w : Frame, Lifts w n ∧ Nonempty (Reader w B n)

theorem transfer {w : Frame} {F : Periods} (st : IntegerST F)
    {n : ℕ → ℕ} (tn : Tendsto n atTop atTop) (rep : Lifts w n) : w.Subspace F := by
  intro ι inst X Y r irr tr hx hi rows
  obtain ⟨A,li,hA,diag,eq⟩ := matrixRows X Y r irr tr rows
  by_cases hd : 2 ≤ Fintype.card ι
  · obtain ⟨S,l,Z,δ,H,pr,nb,le,hδ,hh,hz,faithful,arch,fin⟩ :=
      rep.2 ι X hd hx hi.ne_zero
    have esc (q : ι → ℚ) (hq : q ≠ 0) := faithful q (fun e =>
      hq (funext (Fintype.linearIndependent_iff.mp hi q e)))
    have lim (i : ι) : Tendsto (fun k => (‖form (A.row i) (Z k)‖ *
        finiteNorm S (Z k i)) ^ (n k : ℝ)⁻¹) l (𝓝 (‖Y i‖ / w.p (X i))) := by
      have t := (arch (A.row i)).mul (fin i)
      simp only [Matrix.row_apply,eq,← div_eq_mul_inv,mul_div_mul_left _ _ hδ.ne'] at t
      simp only [Real.mul_rpow (norm_nonneg _) (finiteNorm_nonneg ..)]
      exact t
    have big : Tendsto (fun k => placeProduct S A (Z k) ^ (n k : ℝ)⁻¹) l
        (𝓝 (∏ i, ‖Y i‖ / w.p (X i))) := by
      have hp (k : ℕ) (i : ι) : 0 ≤ ‖form (A.row i) (Z k)‖ * finiteNorm S (Z k i) :=
        mul_nonneg (norm_nonneg _) (finiteNorm_nonneg ..)
      simp only [placeProduct,rootProd _ _ _ (hp _)]
      exact tendsto_finsetProd univ (fun i _ => lim i)
    have bound := normalized st S pr hd A li hA n l (tn.mono_left le) Z H hh hz esc _ big
    rw [prod_div_distrib] at bound
    exact (one_le_div (prod_pos (fun i _ => w.positive _ (hx i).1 (hi.ne_zero i)))).mp bound
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h|h
  · have := Fintype.card_eq_zero_iff.mp h
    simp
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp (show Fintype.card ι = 1 by omega)
  rw [Fintype.prod_unique,Fintype.prod_unique,← eq default,Fintype.sum_unique,norm_mul,
    w.trivial _ (diag default),one_mul]
  exact rep.1 _ (hx _).1 (hx _).2

theorem arithmetic {F : Periods} (st : IntegerST F) (seq : SequenceFields) : Arithmetic F := by
  intro B n tn
  obtain ⟨w,r,read⟩ := seq B n tn
  exact ⟨w,transfer st tn r,read⟩
end CurveDigits
