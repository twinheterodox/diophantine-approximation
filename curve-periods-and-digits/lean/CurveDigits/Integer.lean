module
public import CurveDigits.Rows
public import Mathlib.NumberTheory.Padics.PadicNorm
@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter CurveDigits.Frame
open scoped Classical Topology
variable {ι : Type} [Fintype ι]

def finiteNorm (S : Finset ℕ) (x : ℤ) : ℝ := ∏ p ∈ S, (padicNorm p (x : ℚ) : ℝ)

def form (a : ι → ℂ) (x : ι → ℤ) := ∑ j, a j * (x j : ℂ)

def placeProduct (S : Finset ℕ) (A : Matrix ι ι ℂ) (x : ι → ℤ) :=
  ∏ i, ‖form (A.row i) x‖ * finiteNorm S (x i)

/-- Integer Subspace Theorem with coordinate forms at the finite places.
A proper rational subspace is contained in a rational hyperplane. -/
def IntegerST (F : Periods) : Prop :=
  ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → ∀ (ι : Type) [Fintype ι],
    2 ≤ Fintype.card ι → ∀ (A : Matrix ι ι ℂ), LinearIndependent ℂ A.row →
    (∀ i j, A i j ∈ F) → ∀ ε : ℝ, 0 < ε → ∃ U : Finset (ι → ℚ), (∀ q ∈ U, q ≠ 0) ∧
      ∀ x : ι → ℤ, x ≠ 0 → placeProduct S A x ≤ ‖x‖ ^ (-ε) →
        ∃ q ∈ U, ∑ j, q j * (x j : ℚ) = 0

/-- Coordinates of a sequence-field element, after multiplying a finite
list by one S-unit to clear denominators. The common factor has limiting
root δ. This interface is independent of the chosen coefficient field. -/
def Lifts (w : Frame) (n : ℕ → ℕ) : Prop :=
  (∀ z, z ∈ w.L → w.integral z → w.p z ≤ ‖z‖) ∧
  ∀ (ι : Type) [Fintype ι] (X : ι → w.Ω), 2 ≤ Fintype.card ι →
    (∀ i, X i ∈ w.L ∧ w.integral (X i)) → (∀ i, X i ≠ 0) →
    ∃ (S : Finset ℕ) (l : Filter ℕ) (Z : ℕ → ι → ℤ) (δ H : ℝ),
      (∀ p ∈ S, Nat.Prime p) ∧ l.NeBot ∧ l ≤ atTop ∧ 0 < δ ∧ 0 < H ∧
      (∀ᶠ k in l, Z k ≠ 0 ∧ ‖Z k‖ ≤ Real.exp (H*n k)) ∧
      (∀ q : ι → ℚ, (∑ j, q j • X j) ≠ 0 → ∀ᶠ k in l, (∑ j, q j * (Z k j : ℚ)) ≠ 0) ∧
      (∀ a : ι → ℂ, Tendsto (fun k => ‖form a (Z k)‖ ^ (n k : ℝ)⁻¹) l
        (𝓝 (δ * ‖∑ j, w.c (a j) * X j‖))) ∧
      (∀ i, Tendsto (fun k => finiteNorm S (Z k i) ^ (n k : ℝ)⁻¹) l (𝓝 ((δ*w.p (X i))⁻¹)))

theorem finiteNorm_nonneg (S : Finset ℕ) (z : ℤ) : 0 ≤ finiteNorm S z :=
  prod_nonneg fun _ _ => by exact_mod_cast padicNorm.nonneg (z : ℚ)

theorem rootProd {α : Type} (s : Finset α) (f : α → ℝ) (z : ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ z = ∏ i ∈ s, f i ^ z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,Real.mul_rpow (hf a) (prod_nonneg fun i _ => hf i),ih]

theorem normalized {F : Periods} (st : IntegerST F) (S : Finset ℕ)
    (pr : ∀ p ∈ S, Nat.Prime p) (d : 2 ≤ Fintype.card ι)
    (A : Matrix ι ι ℂ) (hi : LinearIndependent ℂ A.row) (hf : ∀ i j, A i j ∈ F)
    (n : ℕ → ℕ) (l : Filter ℕ) [l.NeBot] (tn : Tendsto n l atTop) (Z : ℕ → ι → ℤ)
    (H : ℝ) (_hh : 0 < H) (hz : ∀ᶠ k in l, Z k ≠ 0 ∧ ‖Z k‖ ≤ Real.exp (H*n k))
    (escape : ∀ q : ι → ℚ, q ≠ 0 → ∀ᶠ k in l, (∑ j, q j * (Z k j : ℚ)) ≠ 0)
    (a : ℝ) (lim : Tendsto (fun k => placeProduct S A (Z k) ^ (n k : ℝ)⁻¹) l (𝓝 a)) :
    1 ≤ a := by
  have cont : Tendsto (fun t : ℝ => Real.exp (H * -t)) (𝓝[>] 0) (𝓝 1) := by
    have c : Continuous (fun t : ℝ => Real.exp (H * -t)) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply le_of_tendsto cont
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have pos : 0 < ε := hε
  obtain ⟨U,hu,hcov⟩ := st S pr ι d A hi hf ε pos
  have avoid := (eventually_all_finset U).mpr fun q h => escape q (hu q h)
  apply ge_of_tendsto lim
  filter_upwards [avoid,hz,tn.eventually (eventually_gt_atTop 0)] with k out h nk
  have low : ‖Z k‖ ^ (-ε) ≤ placeProduct S A (Z k) := by
    by_contra! small
    obtain ⟨q,hq,e⟩ := hcov _ h.1 small.le
    exact out q hq e
  have le := (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr h.1) h.2 (neg_nonpos.mpr pos.le)).trans low
  have upper := Real.rpow_le_rpow (by positivity : 0 ≤ Real.exp (H*n k) ^ (-ε)) le
    (by positivity : (0 : ℝ) ≤ (n k : ℝ)⁻¹)
  rw [← Real.exp_mul,← Real.exp_mul,show (H * (n k : ℝ) * -ε) * (n k : ℝ)⁻¹ = H * -ε by
    have ne : (n k : ℝ) ≠ 0 := by positivity
    field_simp] at upper
  exact upper
end CurveDigits
