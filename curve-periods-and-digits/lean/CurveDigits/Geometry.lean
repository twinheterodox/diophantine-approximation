module
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Flat.Rank
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter IntermediateField
open scoped Classical Topology

open KaehlerDifferential


/- The next definitions express OpenAI Family 382's curve-period field
over ℚ by restriction of scalars. See the source pin in README.md. -/
abbrev algNumbers := algebraicClosure ℚ ℂ

/-- Integrate a list of forms, writing each form as a sum of f dg. -/
def iterateForms {A : Type} (path : ℝ → A → ℂ) : List (List (A × A)) → ℝ → ℂ
  | [], _ => 1
  | η :: rest, t => ∫ s in (0 : ℝ)..t, (η.map (fun fg =>
      path s fg.1 * deriv (fun u => path u fg.2) s)).sum * iterateForms path rest s

def admissible {A : Type} [CommRing A] [Algebra algNumbers A]
    (path : ℝ → A →ₐ[algNumbers] ℂ) : Prop :=
  (∀ f, ContinuousOn (fun s => path s f) (Set.Icc 0 1)) ∧
  (∃ (m : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t m = 1 ∧ ∀ i, i < m → t i < t (i+1) ∧
    ∀ f, ContDiffOn ℝ 1 (fun s => path s f) (Set.Icc (t i) (t (i+1)))) ∧
  (∀ f, path 0 f ∈ algNumbers) ∧ (∀ f, path 1 f ∈ algNumbers)

def integrals : Set ℂ :=
  {z | ∃ (A : Type) (_ : CommRing A) (_ : Algebra algNumbers A)
    (_ : Algebra.Smooth algNumbers A) (path : ℝ → A →ₐ[algNumbers] ℂ),
    Module.rankAtStalk (R := A) Ω[A⁄algNumbers] = 1 ∧ admissible path ∧
    ∃ forms, z = iterateForms (fun s => path s) forms 1}

def periods : IntermediateField ℚ ℂ :=
  (adjoin algNumbers integrals).restrictScalars ℚ

theorem periods_contain (z : ℂ) (hz : IsAlgebraic ℚ z) : z ∈ periods := by
  have h : z ∈ algNumbers := mem_algebraicClosure_iff.mpr hz
  exact (adjoin algNumbers integrals).algebraMap_mem (⟨z,h⟩ : algNumbers)
end CurveDigits
