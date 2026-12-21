module

public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

namespace FamilyGrowth
open Finset Filter Real

noncomputable def poly (d : ℕ) (w : ℕ → ℕ) (x : ℝ) := ∑ i ∈ range d, (w i:ℝ) * x^i

/- Index i of the integer sequences denotes index i+1 of the paper. -/

/-- Theorem 1.2. General weights with polynomial size bounds. -/
theorem general (d : ℕ) (hd : 0 < d) (w : ℕ → ℕ)
    (hp : ∀ j < d, 0 < w j) (hw : ∀ i j, i ≤ j → j < d → w j ≤ w i)
    (c : ℝ) (hc : 1 < c) (hr : (c-1)^2 * (∑ j ∈ range d, (w j:ℝ)*c^j) = w 0)
    (a b : ℕ → ℕ) (ha : ∀ i, 0 < a i) (hm : Monotone a) (hb : ∀ i, 0 < b i)
    (η τ : ℝ) (hη : 0 ≤ η) (hgap : η < τ)
    (hb' : ∀ᶠ i : ℕ in atTop, (b i:ℝ) ≤ ((i:ℝ)+1)^η)
    (hx' : ∀ᶠ i : ℕ in atTop, ((i:ℝ)+1)^(1+τ) ≤ ∏ j ∈ range d, (a (i+j):ℝ)^w j)
    (hg : ∀ H : ℝ, ∃ᶠ i : ℕ in atTop, H < log (a i) / c^(i+1)) :
    Summable (fun i : ℕ => (b i:ℝ) / ∏ j ∈ range d, (a (i+j):ℝ)^w j) ∧
    Irrational (∑' i : ℕ, (b i:ℝ) / ∏ j ∈ range d, (a (i+j):ℝ)^w j) := by
  sorry

/-- Theorem 1.1. Unit numerators for total weight at least two. -/
theorem strict (d : ℕ) (hd : 0 < d) (w : ℕ → ℕ)
    (hp : ∀ j < d, 0 < w j) (hw : ∀ i j, i ≤ j → j < d → w j ≤ w i)
    (hs : 2 ≤ ∑ j ∈ range d, w j)
    (c : ℝ) (hc : 1 < c) (hr : (c-1)^2 * (∑ j ∈ range d, (w j:ℝ)*c^j) = w 0)
    (a : ℕ → ℕ) (ha : ∀ i, 0 < a i) (hm : StrictMono a)
    (hg : ∀ H : ℝ, ∃ᶠ i : ℕ in atTop, H < log (a i) / c^(i+1)) :
    Irrational (∑' i : ℕ, 1 / ∏ j ∈ range d, (a (i+j):ℝ)^w j) := by
  sorry

/-- Proposition 4.1. The comparison with the two earlier bases. -/
theorem roots (d : ℕ) (hd : 0 < d) (w : ℕ → ℕ)
    (hp : ∀ i < d, 0 < w i) (hw : ∀ i j, i ≤ j → j < d → w j ≤ w i)
    (c ψ ρ : ℝ) (hc : 1 < c) (hψ : 1 < ψ) (hρ : 1 < ρ)
    (hr : (c-1)^2 * poly d w c = w 0)
    (hψ' : ψ^d - ψ^(d-1) = 1)
    (hρ' : (ρ-1) * poly d w ρ = w 0 * ρ^(d-1)) :
    ((∀ i < d, w i = w 0) → c = ψ ∧ ρ = ψ) ∧
    (¬ (∀ i < d, w i = w 0) → ψ < c ∧ c < min ρ 2) := by
  sorry

/-- Proposition 4.2. The bound works for any common upper bound m on the vᵢ,
in particular their maximum. -/
theorem products (d : ℕ) (hd : 0 < d) (w : ℕ → ℕ)
    (hp : ∀ i < d, 0 < w i) (hw : ∀ i j, i ≤ j → j < d → w j ≤ w i)
    (c : ℝ) (_hc : 1 < c) (hr : (c-1)^2 * poly d w c = w 0)
    (k g : ℕ) (hk : 0 < k) (v q : ℕ → ℕ)
    (h0 : v 0 * q 0 = w 0) (hq : 0 < q g)
    (hfac : ∀ x : ℝ, poly d w x = poly k v x * poly (g+1) q x)
    (m : ℕ) (hm : ∀ i < k, v i ≤ m)
    (ρ : ℝ) (hρ : 1 < ρ) (hold : (ρ-1)*poly k v ρ = m * ρ^(k-1)) :
    c ≤ ρ ∧ (c = ρ → g = 0 ∧ (∀ i < k, v i = m) ∧ ∀ i < d, w i = w 0) := by
  sorry

theorem staircase (d : ℕ) (hd : 0 < d) (c : ℝ) (hc : 1 < c) :
    (c-1)^2 * poly d (fun i => d-i) c = (d:ℝ) ↔ c = (d+1:ℝ) ^ (1/(d:ℝ)) := by
  sorry

theorem three_two_one (c : ℝ) (hc : 1 < c) :
    (c-1)^2 * (3 + 2*c + c^2) = 3 ↔ c = (4:ℝ) ^ (1/(3:ℝ)) := by
  sorry

end FamilyGrowth
