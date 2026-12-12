module

public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

namespace Weighted
open Filter

/- Index i here denotes index i+1 of the paper. -/

/-- Theorem 1.1. A strictly increasing sequence and unit numerators. -/
theorem sqrt_three (a : ℕ → ℕ) (ha : ∀ i, 0 < a i) (hm : StrictMono a)
    (hg : ∀ H : ℝ, ∃ᶠ i : ℕ in atTop, H < Real.log (a i) / (Real.sqrt 3)^(i+1)) :
    Irrational (∑' i : ℕ, 1 / ((a i : ℝ)^2 * a (i+1))) := by
  sorry

/-- Theorem 1.2. Nondecreasing denominators and positive integer numerators. -/
theorem sqrt_three_general (a b : ℕ → ℕ) (ha : ∀ i, 0 < a i) (hm : Monotone a)
    (hb : ∀ i, 0 < b i) (η τ : ℝ) (hη : 0 ≤ η) (hgap : η < τ)
    (hb' : ∀ᶠ i : ℕ in atTop, (b i:ℝ) ≤ ((i:ℝ)+1)^η)
    (hx' : ∀ᶠ i : ℕ in atTop, ((i:ℝ)+1)^(1+τ) ≤ (a i:ℝ)^2 * a (i+1))
    (hg : ∀ H : ℝ, ∃ᶠ i : ℕ in atTop, H < Real.log (a i) / (Real.sqrt 3)^(i+1)) :
    Summable (fun i : ℕ => (b i:ℝ) / ((a i:ℝ)^2 * a (i+1))) ∧
    Irrational (∑' i : ℕ, (b i:ℝ) / ((a i:ℝ)^2 * a (i+1))) := by
  sorry

end Weighted
