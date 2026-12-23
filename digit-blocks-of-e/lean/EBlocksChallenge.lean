module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.Tactic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Filter Real Polynomial
open scoped Classical

abbrev Word := ℕ → ℕ

def blocks {α : Type} (v : ℕ → α) (M n : ℕ) : ℕ :=
  ((range (M+1-n)).image (fun a (i : Fin n) => v (a+i.val))).card

def code (b : ℕ) (x : ℝ) (n : ℕ) := ⌊Int.fract x * (b : ℝ)^n⌋₊

def digit (b : ℕ) (x : ℝ) : Word := fun i => code b x (i+1) - b * code b x i

def window {α : Type} (v : ℕ → α) (n a : ℕ) (i : Fin n) : α := v (a+i.val)

def complexity (b : ℕ) (x : ℝ) (n : ℕ) : ℕ :=
  (Set.range (window (digit b x) n)).ncard

def mesh (s : ℕ) := 6291456*s

def sizeUnit (s d L : ℕ) := 10000 + 1000*mesh (800000*s) + d + L + s +
  (15*s*mesh (800000*s) + (4*s+1)*(813900*s) + (1000*s+1)*(500*(15*s)))

def threshold (s d L : ℕ) := 49 * (4*s+2) * sizeUnit s d L

def evalAtE : ℚ[X] →+* ℝ := (aeval (exp 1) : ℚ[X] →ₐ[ℚ] ℝ).toRingHom

def spec (P : ℚ[X][X]) : ℝ[X] := P.map evalAtE

def zBound (P : ℚ[X][X]) : ℕ :=
  ∑ m : Fin (P.natDegree+1), (P.coeff m.val).natDegree

def commonDen (P : ℚ[X][X]) : ℕ :=
  ∏ m : Fin (P.natDegree+1), ∏ r : Fin (zBound P+1), ((P.coeff m.val).coeff r.val).den

def integerCoeff (P : ℚ[X][X]) (m r : ℕ) : ℤ :=
  let q := (P.coeff m).coeff r
  q.num * (commonDen P / q.den : ℕ)

def heightBound (P : ℚ[X][X]) : ℕ :=
  3 ^ zBound P * ∑ m : Fin (P.natDegree+1), ∑ r : Fin (zBound P+1),
    (integerCoeff P m.val r.val).natAbs

def constantP (P : ℚ[X][X]) := threshold P.natDegree (zBound P) (heightBound P)

variable {b n K C : ℕ}

theorem theorem_one (hb : 2 ≤ b) :
    (∀ n : ℕ, (n:ℝ)*log (log n)/100000 < complexity b (exp 1) n) ∧
    Filter.Tendsto (fun n : ℕ => (complexity b (exp 1) n:ℝ) / n) Filter.atTop Filter.atTop := by
  sorry

theorem theorem_two_real (hb : 2 ≤ b) (c : ℝ) (hc : 1 ≤ c)
    (hK : (K:ℝ) = 32*c) (hx : 96000*c ≤ log (log n)) :
    c*n < blocks (digit b (exp 1)) (K*n) n := by
  sorry

theorem theorem_two (hb : 2 ≤ b) (hc : 1 ≤ C) :
    (96000*(C:ℝ) ≤ log (log n) → C*n < blocks (digit b (exp 1)) (32*C*n) n) ∧
    (100000000*(C:ℝ) ≤ log (log n) → C*n < blocks (digit b (exp 1)) (11*C*n) n) := by
  sorry

variable {ξ : ℝ} {P : ℚ[X][X]}

theorem theorem_three (hx : Transcendental ℚ ξ) (hp : Irreducible P)
    (hz : (spec P).IsRoot (Int.fract ξ)) :
    0 < constantP P ∧
    (∀ b n C : ℕ, 2 ≤ b → 1 ≤ C → (constantP P:ℝ)*C ≤ log (log n) →
      C*n < blocks (digit b ξ) (15*P.natDegree*C*n) n) ∧
    (∀ᶠ n : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      (n:ℝ) * log (log n) / (2 * (constantP P:ℝ)) < complexity b ξ n) := by
  sorry

theorem algebraic_over_e (hx : Transcendental ℚ ξ)
    (ha : IsAlgebraic (IntermediateField.adjoin ℚ {exp 1}) ξ) :
    ∃ P : ℚ[X][X], Irreducible P ∧ (spec P).IsRoot (Int.fract ξ) ∧
    0 < constantP P ∧
    (∀ b n C : ℕ, 2 ≤ b → 1 ≤ C → (constantP P:ℝ)*C ≤ log (log n) →
      C*n < blocks (digit b ξ) (15*P.natDegree*C*n) n) ∧
    (∀ᶠ n : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      (n:ℝ) * log (log n) / (2 * (constantP P:ℝ)) < complexity b ξ n) := by
  sorry

end EBlocks
