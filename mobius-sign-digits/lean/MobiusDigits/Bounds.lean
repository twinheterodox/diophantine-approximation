module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
namespace MobiusDigits
open Filter Finset
open scoped Topology

variable {K : Type} [Field K]

def Pisot (ι : K →+* ℝ) (β : K) : Prop :=
  1 < ι β ∧ IsIntegral ℤ β ∧
  ∀ φ : K →+* ℂ, φ ≠ Complex.ofRealHom.comp ι → ‖φ β‖ < 1

/-- Starting with a candidate value, successively remove digits. -/
def state (β : K) (c : ℕ → K) (S : K) : ℕ → K
  | 0 => S
  | n+1 => β * (state β c S n - c n)


variable {ι : K →+* ℝ} {β : K} {c : ℕ → K} {S : K}

theorem bound_digits {A : Type} [NormedField A] (φ : K →+* A) (hc : (Set.range c).Finite) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖φ (c n)‖ ≤ M := by
  obtain ⟨M,hM⟩ := (hc.image (fun x => ‖φ x‖)).bddAbove
  have h (n : ℕ) : ‖φ (c n)‖ ≤ M := hM ⟨c n,⟨n,rfl⟩,rfl⟩
  exact ⟨M,(norm_nonneg _).trans (h 0),h⟩

theorem geometric (hβ : Pisot ι β) :
    HasSum (fun n : ℕ => (ι β)⁻¹^n) (1 - (ι β)⁻¹)⁻¹ :=
  hasSum_geometric_of_lt_one (inv_nonneg.mpr (zero_le_one.trans hβ.1.le))
    (inv_lt_one_of_one_lt₀ hβ.1)

theorem real_bound (hβ : Pisot ι β) (hc : (Set.range c).Finite)
    (hs : HasSum (fun n => ι (c n) * (ι β)⁻¹^n) (ι S)) :
    ∃ M : ℝ, ∀ k, ‖ι (state β c S k)‖ ≤ M := by
  have hp : 0 < ι β := zero_lt_one.trans hβ.1
  have eq (k : ℕ) : HasSum (fun n => ι (c (k+n)) * (ι β)⁻¹^n) (ι (state β c S k)) := by
    induction k with
    | zero => simpa [state] using hs
    | succ k ih =>
      have h := ((hasSum_nat_add_iff' 1).mpr ih).mul_left (ι β)
      simp only [sum_range_one,add_zero,pow_zero,mul_one] at h
      rw [state,map_mul,map_sub]
      refine h.congr_fun fun n => ?_
      rw [show k+(n+1) = k+1+n by omega,pow_succ]
      field_simp
  obtain ⟨M,_,hm⟩ := bound_digits ι hc
  refine ⟨M * (1 - (ι β)⁻¹)⁻¹,fun k => ?_⟩
  rw [← (eq k).tsum_eq]
  apply tsum_of_norm_bounded ((geometric hβ).mul_left M)
  intro n
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (ι β)⁻¹^n)]
  exact mul_le_mul_of_nonneg_right (hm _) (by positivity)

theorem other_bound (φ : K →+* ℂ) (hφ : ‖φ β‖ < 1) (hc : (Set.range c).Finite) (S : K) :
    ∃ M : ℝ, ∀ k, ‖φ (state β c S k)‖ ≤ M := by
  obtain ⟨C,hC,h⟩ := bound_digits φ hc
  have hp : 0 < 1 - ‖φ β‖ := sub_pos.mpr hφ
  let M := ‖φ S‖ + C / (1 - ‖φ β‖)
  have h0 : ‖φ S‖ ≤ M := le_add_of_nonneg_right (by positivity)
  have h1 : ‖φ β‖ * (M+C) ≤ M := by
    have ht : C ≤ M*(1 - ‖φ β‖) := by
      unfold M
      rw [add_mul,div_mul_cancel₀ _ hp.ne']
      exact le_add_of_nonneg_left (by positivity)
    nlinarith
  refine ⟨M,fun k => ?_⟩
  induction k with
  | zero => exact h0
  | succ n ih =>
    rw [state,map_mul,map_sub,norm_mul]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ih (h n)))
      (norm_nonneg _)).trans h1

end MobiusDigits
