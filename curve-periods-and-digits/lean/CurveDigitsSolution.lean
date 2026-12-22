module
public import CurveDigits

@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter IntermediateField
open scoped Classical Topology

open CurveDigits.Frame

theorem linearDisjoint
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma) :
    periods.LinearDisjoint (adjoin ℚ (generators LinearWord)) :=
  linear_disjoint (arithmetic st seq) (factors cuts)

theorem withEdits
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma) :
    periods.LinearDisjoint (adjoin ℚ (generators Editable)) :=
  edited_disjoint (arithmetic st seq) (factors cuts)

theorem independenceOverPeriods {ι : Type} [Fintype ι]
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma)
    (chen : IndependentSeries) (b : ι → ℕ) (x : ι → ℝ) (hb : ∀ i, 2 ≤ b i)
    (mult : Independent (fun i => (b i : ℚ))) (hi : ∀ i, Irrational (x i))
    (hl : ∀ i, LinearWord (b i) (x i)) :
    AlgebraicIndependent periods (fun i => (x i : ℂ)) :=
  independent_bases (arithmetic st seq) (factors cuts) periods_contain chen b x hb mult hi hl

theorem adjoiningPi {ι : Type} [Fintype ι]
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma)
    (chen : IndependentSeries) (hp : (Real.pi : ℂ) ∈ periods) (tp : Transcendental ℚ (Real.pi : ℂ))
    (b : ι → ℕ) (x : ι → ℝ) (hb : ∀ i, 2 ≤ b i)
    (mult : Independent (fun i => (b i : ℚ))) (hi : ∀ i, Irrational (x i))
    (hl : ∀ i, LinearWord (b i) (x i)) :
    AlgebraicIndependent ℚ (Sum.elim (fun i => (x i : ℂ)) (fun _ : Unit => (Real.pi : ℂ))) :=
  with_pi (arithmetic st seq) (factors cuts) periods_contain chen hp tp b x hb mult hi hl

theorem binaryDecimalPi
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma)
    (chen : IndependentSeries) (hp : (Real.pi : ℂ) ∈ periods) (tp : Transcendental ℚ (Real.pi : ℂ))
    (x y : ℝ) (hx : Irrational x) (hy : Irrational y)
    (lx : LinearWord 2 x) (ly : LinearWord 10 y) :
    AlgebraicIndependent ℚ (Sum.elim (fun i : Bool => ((if i then x else y : ℝ) : ℂ))
      (fun _ : Unit => (Real.pi : ℂ))) :=
  binary_decimal (arithmetic st seq) (factors cuts) periods_contain chen hp tp x y hx hy lx ly

theorem commonPrefixes {ι : Type} [Fintype ι]
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma) (b : ι → ℕ) (x : ι → ℝ)
    (hb : ∀ i, 2 ≤ b i) (h : CommonBlocks b x) :
    periods.LinearDisjoint (adjoin ℚ (family x)) :=
  finite_blocks (arithmetic st seq) (factors cuts) b x hb h

theorem commonEdits {ι : Type} [Fintype ι]
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma) (b : ι → ℕ) (x : ι → ℝ)
    (hb : ∀ i, 2 ≤ b i) (h : CommonEdits b x) :
    periods.LinearDisjoint (adjoin ℚ (family x)) :=
  finite_edits (arithmetic st seq) (factors cuts) b x hb h

theorem readLength {b : ℕ} {x : ℝ} {C : ℝ}
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma)
    (hb : 2 ≤ b) (hi : Irrational x) (alg : IsAlgebraic periods (x : ℂ)) (hC : 1 ≤ C) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ᶠ n : ℕ in atTop, C*n < (blocks (digit b x) (L*n) n : ℝ) :=
  read_length (arithmetic st seq) (factors cuts) periods_contain hb hi alg hC

theorem editDistance {b : ℕ} {x : ℝ} {C : ℝ}
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma)
    (hb : 2 ≤ b) (hi : Irrational x) (alg : IsAlgebraic periods (x : ℂ)) (hC : 1 ≤ C) :
    Tendsto (fun M : ℕ => (minEdits b x C M : ℝ) / Real.log M) atTop atTop :=
  distance_diverges (arithmetic st seq) (factors cuts) periods_contain hb hi alg hC

theorem sqrtPi {C : ℝ}
    (st : IntegerST periods) (seq : SequenceFields) (cuts : FactorLemma)
    (hp : (Real.pi : ℂ) ∈ periods) (hC : 1 ≤ C) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ᶠ n : ℕ in atTop,
      C*n < (blocks (digit 10 (Real.sqrt Real.pi)) (L*n) n : ℝ) :=
  decimal_sqrt_pi (arithmetic st seq) (factors cuts) periods_contain hp hC

end CurveDigits
