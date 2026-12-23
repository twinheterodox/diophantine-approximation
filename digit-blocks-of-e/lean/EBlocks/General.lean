module
public import EBlocks.ClearHeight
public import EBlocks.Relation
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
open Filter
variable {ξ : ℝ} {P : ℚ[X][X]}

/-- Theorem 3, for any chosen irreducible defining equation. -/
theorem theorem_three (hx : Transcendental ℚ ξ) (hp : Irreducible P)
    (hz : (spec P).IsRoot (Int.fract ξ)) :
    0 < constantP P ∧
    (∀ b n C : ℕ, 2 ≤ b → 1 ≤ C → (constantP P:ℝ)*C ≤ log (log n) →
      C*n < blocks (digit b ξ) (15*P.natDegree*C*n) n) ∧
    (∀ᶠ n : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      (n:ℝ) * log (log n) / (2 * (constantP P:ℝ)) < complexity b ξ n) := by
  have hA : 0 < constantP P := threshold_pos P.natDegree (zBound P) (heightBound P)
  have h : ∀ b n C : ℕ, 2 ≤ b → 1 ≤ C → (constantP P:ℝ)*C ≤ log (log n) →
      C*n < blocks (digit b ξ) (15*P.natDegree*C*n) n := by
    intro b n C hb hc hn
    unfold constantP at hn
    exact integral_result (ξ := ξ) (n := n) (b := b) (C := C) (height_data P) (cleared_ne P hp.ne_zero) (cleared_real P hz)
      (cleared_roots P hp (fract_trans hx) hz) (spec_degree hp.ne_zero hz) hb hc hn
  exact ⟨hA,h,uniform_growth (x := ξ) (A := (constantP P:ℝ)) (Nat.cast_pos.mpr hA) P.natDegree (fun b n C hb _ => h b n C hb)⟩

/-- Theorem 3, including existence of an equation for each number in the class. -/
theorem algebraic_over_e (hx : Transcendental ℚ ξ)
    (ha : IsAlgebraic (IntermediateField.adjoin ℚ {exp 1}) ξ) :
    ∃ P : ℚ[X][X], Irreducible P ∧ (spec P).IsRoot (Int.fract ξ) ∧
    0 < constantP P ∧
    (∀ b n C : ℕ, 2 ≤ b → 1 ≤ C → (constantP P:ℝ)*C ≤ log (log n) →
      C*n < blocks (digit b ξ) (15*P.natDegree*C*n) n) ∧
    (∀ᶠ n : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      (n:ℝ) * log (log n) / (2 * (constantP P:ℝ)) < complexity b ξ n) := by
  obtain ⟨P,hp,hz⟩ := exists_relation ha
  exact ⟨P,hp,hz,theorem_three hx hp hz⟩

end EBlocks
