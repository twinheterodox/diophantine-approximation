module
public import CurveDigits.Imports
@[expose] public section
noncomputable section
namespace CurveDigits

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
variable (w : Frame)
abbrev Periods := IntermediateField ℚ ℂ

/-- Finite linear combinations of earlier coordinates. -/
inductive Comb (F : Periods) (S : Set w.Ω) : w.Ω → Prop
  | zero : Comb F S 0
  | term {a : ℂ} {x} : a ∈ F → x ∈ S → Comb F S (w.c a * x)
  | add {x y} : Comb F S x → Comb F S y → Comb F S (x+y)

/-- Normalized Subspace Theorem, Chen (10) with triangular period
forms at infinity and coordinate forms at the finite places. The
outside term vanishes for S-integral coordinates. -/
def Subspace (F : Periods) : Prop :=
  ∀ (ι : Type) [Fintype ι] (X Y : ι → w.Ω) (r : ι → ι → Prop),
    (∀ i, ¬r i i) → (∀ i j k, r i j → r j k → r i k) →
    (∀ i, X i ∈ w.L ∧ w.integral (X i)) → LinearIndependent ℚ X →
    (∀ i, ∃ a : ℂ, a ∈ F ∧ a ≠ 0 ∧
      w.Comb F (X '' {j | r j i}) (Y i - w.c a * X i)) →
    (∏ i, w.p (X i)) ≤ ∏ i, ‖Y i‖

theorem unz (g : w.G) : w.u g ≠ 0 := w.independent.ne_zero g

theorem fnz (a b : w.G) : w.factor a b ≠ 0 := by
  intro h
  have := w.shift a b
  rw [h, Rat.cast_zero, zero_mul] at this
  exact mul_ne_zero (w.unz _) (w.unz _) this

theorem scale (a b : w.G) : ‖w.u (a+b)‖ = ‖w.u a‖ * ‖w.u b‖ := by
  rw [← norm_mul, w.shift, norm_mul, ← map_ratCast w.c, w.trivial _ (by exact_mod_cast w.fnz a b), one_mul]

theorem Comb.sum {F : Periods} {S : Set w.Ω} {ι : Type} (s : Finset ι) (f : ι → w.Ω)
    (h : ∀ i ∈ s, w.Comb F S (f i)) : w.Comb F S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Comb.zero (w := w) (F := F) (S := S))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact .add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem boundSum {ι : Type} (s : Finset ι) (f : ι → w.Ω) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, ‖f i‖ ≤ b) : ‖∑ i ∈ s, f i‖ ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max ..)
      (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

end Frame
end CurveDigits
