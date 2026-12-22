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

-- Use the same instance search depth as the Lake build when compiling this file directly.
set_option maxSynthPendingDepth 3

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

/-- The sequence fields of Chen §4.1. The norm in Ω is the ultralimit
of the n-th roots, hence trivial on nonzero constants. Units are chosen
up to rational factors. The finite-place cost p is the reciprocal of
the normalized product at the primes of the bases. -/
structure Frame where
  Ω : Type
  [normed : NormedField Ω]
  [rat : CharZero Ω]
  [ultra : IsUltrametricDist Ω]
  c : ℂ →+* Ω
  trivial : ∀ z, z ≠ 0 → ‖c z‖ = 1
  L : Subfield Ω
  G : Type
  [grp : AddCommGroup G]
  [ord : LinearOrder G]
  [ordered : IsOrderedAddMonoid G]
  u : G → Ω
  unit_mem : ∀ g, u g ∈ L
  origin : u 0 = 1
  independent : LinearIndependent ℚ u
  compat : ∀ {a b}, a ≤ b → ‖u a‖ ≤ ‖u b‖
  factor : G → G → ℚ
  shift : ∀ a b, u a * u b = (factor a b : Ω) * u (a+b)
  integral : Ω → Prop
  clear : ∀ Z : Finset Ω, (∀ z ∈ Z, z ∈ L) →
    ∃ b : Ω, b ≠ 0 ∧ b ∈ L ∧ ∀ z ∈ Z, integral (b*z)
  stable : ∀ z g, z ∈ L → integral z → integral (z * u g)
  p : Ω → ℝ
  positive : ∀ z, z ∈ L → z ≠ 0 → 0 < p z
  finite : ∀ z g, z ∈ L → p (z * u g) = p z * ‖u g‖

attribute [instance] Frame.normed Frame.rat Frame.ultra Frame.grp Frame.ord Frame.ordered

namespace Frame
abbrev Periods := IntermediateField ℚ ℂ

end Frame
open CurveDigits.Frame

abbrev Word := ℕ → ℕ

/-- Only entries before M are read. Overlaps are allowed. -/
def blocks {α : Type} (v : ℕ → α) (M n : ℕ) : ℕ :=
  ((range (M+1-n)).image (fun a (i : Fin n) => v (a+i.val))).card

def code (b : ℕ) (x : ℝ) (n : ℕ) := ⌊Int.fract x * (b : ℝ)^n⌋₊

/-- Fractional digits, with terminating expansions at radix rationals. -/
def digit (b : ℕ) (x : ℝ) : Word := fun i => code b x (i+1) - b * code b x i

def alphabet (b : ℕ) (v : Word) := ∀ i, v i < b

def errors (u v : Word) (n M : ℕ) := (Ico n M).filter fun i => u i ≠ v i

def Simple (b : ℕ) (C : ℝ) (M : ℕ) (v : Word) : Prop :=
  alphabet b v ∧ ∀ n, 1 ≤ n → n ≤ M → (blocks v M n : ℝ) ≤ C * n

def LinearWord (b : ℕ) (x : ℝ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ M n, 1 ≤ n → blocks (digit b x) M n ≤ C*n

def Editable (b : ℕ) (x : ℝ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ M : ℕ in atTop, ∃ v, Simple b C M v ∧
    ((errors (digit b x) v 0 M).card : ℝ) ≤ C * Real.log M

def generators (P : ℕ → ℝ → Prop) : Set ℂ :=
  {z | ∃ x : ℝ, z = x ∧ ∃ b, 2 ≤ b ∧ P b x}

section
variable {ι : Type}
def family (x : ι → ℝ) := Set.range fun i => (x i : ℂ)

/-- Arbitrarily large block lengths and prefix-to-block ratios simultaneously. -/
def CommonBlocks (b : ι → ℕ) (x : ι → ℝ) :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ N : ℕ, ∃ n M : ℕ, N ≤ n ∧ N*n ≤ M ∧
    ∀ i, blocks (digit (b i) (x i)) M n ≤ C*n

def CommonEdits (b : ι → ℕ) (x : ι → ℝ) :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧ ∀ i, ∃ v, Simple (b i) C M v ∧
    ((errors (digit (b i) (x i)) v 0 M).card : ℝ) ≤ C * Real.log M

end

def minEdits (b : ℕ) (x C : ℝ) (M : ℕ) : ℕ :=
  sInf {d | ∃ v, Simple b C M v ∧ (errors (digit b x) v 0 M).card = d}

def ContainsAlgebraics (F : Periods) := ∀ z : ℂ, IsAlgebraic ℚ z → z ∈ F

def Independent {ι : Type} [Fintype ι] (r : ι → ℚ) : Prop :=
  ∀ e : ι → ℤ, (∏ i, r i ^ e i) = 1 → ∀ i, e i = 0

/-- Chen, Theorem 3, at the real place of the rationals. -/
def IndependentSeries : Prop :=
  ∀ (ι : Type) [Fintype ι] (r : ι → ℚ) (a : ι → ℕ → ℚ) (x : ι → ℝ),
    Independent r → (∀ i, r i ≠ 0 ∧ |(r i : ℝ)| < 1) →
    (∀ i, (Set.range (a i)).Finite) →
    (∀ i, ∃ C : ℕ, ∀ M n, 1 ≤ n → blocks (a i) M n ≤ C*n) →
    (∀ i, Tendsto (fun m : ℕ => ∑ j ∈ range m, (a i j : ℝ) * (r i : ℝ)^j)
      atTop (𝓝 (x i))) →
    (∀ i, Transcendental ℚ (x i : ℂ)) → AlgebraicIndependent ℚ (fun i => (x i : ℂ))

/-- Chen Lemma 2.1 for finite rational alphabets at 1/b. With b, C and
the alphabet fixed, D bounds the number of weights, their sizes, the base
in the denominator bound, and start multiplicity in each aligned window. -/
def FactorLemma : Prop :=
  ∀ (b C : ℕ) (A : Finset ℚ), 2 ≤ b → 1 ≤ C → ∃ D : ℕ, 1 ≤ D ∧
    ∀ (a : ℕ → ℚ) (n M : ℕ), (∀ i, a i ∈ A) → 2 ≤ n → n ≤ M → blocks a M n ≤ C*n →
    ∃ (y : Fin D → ℝ) (N : ℕ) (t : Fin N → Fin D) (s : Fin N → ℕ),
      (∀ j, |y j| ≤ D ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ D^n ∧ ∃ z : ℤ, y j * m = z) ∧
      (∀ l, (univ.filter (fun i => s i / n = l)).card ≤ D) ∧
      (∑ i ∈ range M, (a i : ℝ) * ((b : ℝ)⁻¹)^i) = ∑ i, y (t i) * ((b : ℝ)⁻¹)^(s i)

def Bounded (x : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ k, |x k| ≤ C

/-- Restriction of the quotient map of Chen §4.1 to bounded real sequences.
The bound B restricts the primes to those occurring in the bases 2,...,B.
The last clause is a single monomial, with zero allowed when its degree
escapes to infinity. -/
structure Reader (w : Frame) (B : ℕ) (n : ℕ → ℕ) where
  read : (ℕ → ℝ) → w.Ω
  constant : ∀ x : ℝ, read (fun _ => x) = w.c x
  plus : ∀ f g, Bounded f → Bounded g → read (fun k => f k + g k) = read f + read g
  times : ∀ f g, Bounded f → Bounded g → read (fun k => f k * g k) = read f * read g
  small : ∀ (f : ℕ → ℝ), Bounded f → ∀ (b L : ℕ) (C : ℝ), 2 ≤ b →
    (∀ᶠ k in atTop, |f k| ≤ C * ((b : ℝ)⁻¹)^(L*n k)) → ‖read f‖ ≤ ((b : ℝ)⁻¹)^L
  rational : ∀ f, Bounded f → ∀ D : ℕ, (∀ k, ∃ m : ℕ, 1 ≤ m ∧ m ≤ D^(n k) ∧
    ∃ t : ℤ, f k * m = t) → read f ∈ w.L
  monomial : ∀ (b : ℕ), 2 ≤ b → b ≤ B → ∀ (s : ℕ → ℕ) (e : ℕ → ℤ),
    Bounded (fun k => (e k : ℝ)) → ∃ (q : ℚ) (g : w.G),
      read (fun k => (e k : ℝ) * ((b : ℝ)⁻¹)^(s k)) = q • w.u g

section
variable {ι : Type} [Fintype ι]
def finiteNorm (S : Finset ℕ) (x : ℤ) : ℝ := ∏ p ∈ S, (padicNorm p (x : ℚ) : ℝ)

def form (a : ι → ℂ) (x : ι → ℤ) := ∑ j, a j * (x j : ℂ)

def placeProduct (S : Finset ℕ) (A : Matrix ι ι ℂ) (x : ι → ℤ) :=
  ∏ i, ‖form (A.row i) x‖ * finiteNorm S (x i)

end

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

/-- Field of sequences and ordered monomials, with no reference to periods. -/
def SequenceFields : Prop :=
  ∀ (B : ℕ) (n : ℕ → ℕ), Tendsto n atTop atTop →
    ∃ w : Frame, Lifts w n ∧ Nonempty (Reader w B n)

theorem linearDisjoint
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma) :
    periods.LinearDisjoint (adjoin ℚ (generators LinearWord)) := by
  sorry

theorem withEdits
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma) :
    periods.LinearDisjoint (adjoin ℚ (generators Editable)) := by
  sorry

theorem independenceOverPeriods {ι : Type} [Fintype ι]
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma)
    (chen : IndependentSeries) (b : ι → ℕ) (x : ι → ℝ) (hb : ∀ i, 2 ≤ b i)
    (mult : Independent (fun i => (b i : ℚ))) (hi : ∀ i, Irrational (x i))
    (hl : ∀ i, LinearWord (b i) (x i)) :
    AlgebraicIndependent periods (fun i => (x i : ℂ)) := by
  sorry

theorem adjoiningPi {ι : Type} [Fintype ι]
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma)
    (chen : IndependentSeries) (hp : (Real.pi : ℂ) ∈ periods) (tp : Transcendental ℚ (Real.pi : ℂ))
    (b : ι → ℕ) (x : ι → ℝ) (hb : ∀ i, 2 ≤ b i)
    (mult : Independent (fun i => (b i : ℚ))) (hi : ∀ i, Irrational (x i))
    (hl : ∀ i, LinearWord (b i) (x i)) :
    AlgebraicIndependent ℚ (Sum.elim (fun i => (x i : ℂ)) (fun _ : Unit => (Real.pi : ℂ))) := by
  sorry

theorem binaryDecimalPi
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma)
    (chen : IndependentSeries) (hp : (Real.pi : ℂ) ∈ periods) (tp : Transcendental ℚ (Real.pi : ℂ))
    (x y : ℝ) (hx : Irrational x) (hy : Irrational y)
    (lx : LinearWord 2 x) (ly : LinearWord 10 y) :
    AlgebraicIndependent ℚ (Sum.elim (fun i : Bool => ((if i then x else y : ℝ) : ℂ))
      (fun _ : Unit => (Real.pi : ℂ))) := by
  sorry

theorem commonPrefixes {ι : Type} [Fintype ι]
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma) (b : ι → ℕ) (x : ι → ℝ)
    (hb : ∀ i, 2 ≤ b i) (h : CommonBlocks b x) :
    periods.LinearDisjoint (adjoin ℚ (family x)) := by
  sorry

theorem commonEdits {ι : Type} [Fintype ι]
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma) (b : ι → ℕ) (x : ι → ℝ)
    (hb : ∀ i, 2 ≤ b i) (h : CommonEdits b x) :
    periods.LinearDisjoint (adjoin ℚ (family x)) := by
  sorry

theorem readLength {b : ℕ} {x : ℝ} {C : ℝ}
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma)
    (hb : 2 ≤ b) (hi : Irrational x) (alg : IsAlgebraic periods (x : ℂ)) (hC : 1 ≤ C) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ᶠ n : ℕ in atTop, C*n < (blocks (digit b x) (L*n) n : ℝ) := by
  sorry

theorem editDistance {b : ℕ} {x : ℝ} {C : ℝ}
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma)
    (hb : 2 ≤ b) (hi : Irrational x) (alg : IsAlgebraic periods (x : ℂ)) (hC : 1 ≤ C) :
    Tendsto (fun M : ℕ => (minEdits b x C M : ℝ) / Real.log M) atTop atTop := by
  sorry

theorem sqrtPi {C : ℝ}
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma)
    (hp : (Real.pi : ℂ) ∈ periods) (hC : 1 ≤ C) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ᶠ n : ℕ in atTop,
      C*n < (blocks (digit 10 (Real.sqrt Real.pi)) (L*n) n : ℝ) := by
  sorry

end CurveDigits
