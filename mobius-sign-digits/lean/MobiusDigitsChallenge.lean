module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace MobiusDigits
open Filter Finset

variable {K : Type} [Field K] [NumberField K] {I : Type}
variable {ι : K →+* ℝ} {β : K} {u : ℕ → ℤ} {m A M e n : ℕ} {c : ℕ → K}

def Pisot (ι : K →+* ℝ) (β : K) : Prop :=
  1 < ι β ∧ IsIntegral ℤ β ∧
  ∀ φ : K →+* ℂ, φ ≠ Complex.ofRealHom.comp ι → ‖φ β‖ < 1

def valid (u : ℕ → ℤ) : Prop :=
  u 0 = 0 ∧ (∀ e, |u e| ≤ 1) ∧ (∃ e > 0, u e = 0) ∧ (∃ e > 0, u e ≠ 0)

def arith (u : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, u (n.factorization p)

def gcdSpec (u : ℕ → ℤ) (g : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ g ↔ ∀ e, u e ≠ 0 → d ∣ e

def active {m : ℕ} (u : ℕ → ℤ) (a : (ZMod m)ˣ) : Prop :=
  ∃ g, gcdSpec u g ∧ ∃ z : (ZMod m)ˣ, z^g = a

def G {m : ℕ} (u : ℕ → ℤ) (a : (ZMod m)ˣ) (z : ℝ) :=
  ∑' n : ℕ, if (n:ZMod m) = a.val then (arith u n:ℝ) * z^n else 0

def signSeries {m : ℕ} (a : (ZMod m)ˣ) (ε : ℤ) (z : ℝ) :=
  ∑' n : ℕ, if (n:ZMod m) = a.val ∧ ArithmeticFunction.moebius n = ε then z^n else 0

def pm (b : Bool) (e : ℕ) : ℤ := if e = 1 then (if b then 1 else -1) else 0

def binary (ε : ℤ) : ℝ :=
  ∑' n : ℕ, if ArithmeticFunction.moebius n = ε then (2:ℝ)⁻¹ ^ n else 0

theorem binary_independent (p q b : ℚ) (he : (b:ℝ) + ((p:ℝ) * binary 1 + (q:ℝ) * binary (-1)) = 0) :
    b = 0 ∧ p = 0 ∧ q = 0 := by sorry

theorem binary_difference (t : ℚ) : Irrational (binary 1 - (t:ℝ) * binary (-1)) := by sorry

theorem signs [NeZero m] (hβ : Pisot ι β) (s : Finset I) (a : I → (ZMod m)ˣ)
    (r : I → ℕ) (hr : ∀ i ∈ s, 0 < r i)
    (hd : ∀ i ∈ s, ∀ j ∈ s, r i = r j → a i = a j → i = j)
    (p q : I → K) (b : K) (he : ι b + (∑ i ∈ s,
      (ι (p i) * signSeries (a i) 1 ((ι β)⁻¹^(r i)) +
        ι (q i) * signSeries (a i) (-1) ((ι β)⁻¹^(r i)))) = 0) :
    b = 0 ∧ ∀ i ∈ s, p i = 0 ∧ q i = 0 := by sorry

theorem vanishes [NeZero m] (u : ℕ → ℤ) (hu : valid u) (a : (ZMod m)ˣ) :
    (∀ z : ℝ, |z| < 1 → G u a z = 0) ↔ ¬ active u a := by sorry

theorem independence [NeZero m] (hβ : Pisot ι β) (s : Finset I)
    (u : I → ℕ → ℤ) (a : I → (ZMod m)ˣ) (r : I → ℕ) (c : I → K)
    (hu : ∀ i ∈ s, valid (u i)) (ha : ∀ i ∈ s, active (u i) (a i))
    (hr : ∀ i ∈ s, 0 < r i)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, r i = r j → a i = a j → u i = u j → i = j)
    (b : K) (he : ι b + (∑ i ∈ s, ι (c i) * G (u i) (a i) ((ι β)⁻¹^(r i))) = 0) :
    b = 0 ∧ ∀ i ∈ s, c i = 0 := by sorry

theorem supported_iff [NeZero m] (hu : valid u) (hM : 0 < M) (a : (ZMod m)ˣ) :
    active u a ↔ ∃ n : ℕ, 0 < n ∧ n.Coprime M ∧ (n:ZMod m) = a.val ∧ arith u n ≠ 0 := by sorry

theorem isolated (hβ : Pisot ι β) (hc : (Set.range c).Finite)
    (hg : ∀ L : ℕ, ∃ x > L, c x ≠ 0 ∧
      ∀ j : ℕ, x ≤ j + L → j ≤ x + L → j ≠ x → c j = 0)
    (S : K) : ¬ HasSum (fun n => ι (c n) * (ι β)⁻¹^n) (ι S) := by sorry

theorem neighbors (hM : 0 < M) (hA : 0 < A) (he : 0 < e)
    (s : Finset ℕ) (hs : ∀ k ∈ s, 0 < k) (L : ℕ) :
    ∃ p > L + A + M, p.Prime ∧ p ≡ 1 [MOD M] ∧
      ∀ j : ℕ, A*p^e ≤ j + L → j ≤ A*p^e + L → j ≠ A*p^e →
      ∀ k ∈ s, ∀ r : ℕ, r ∣ M → r ∣ j →
      ∃ q : ℕ, q.Prime ∧ (j/r).factorization q = k := by sorry

theorem mu (n : ℕ) : arith (pm false) n = ArithmeticFunction.moebius n := by sorry

theorem mu_sq (n : ℕ) : arith (pm true) n = ArithmeticFunction.moebius n ^ 2 := by sorry

def complexG {m : ℕ} (u : ℕ → ℤ) (a : (ZMod m)ˣ) (z : ℂ) :=
  ∑' n : ℕ, if (n:ZMod m) = a.val then (arith u n:ℂ) * z^n else 0

theorem disk {m : ℕ} [NeZero m] (u : ℕ → ℤ) (hu : valid u) (a : (ZMod m)ˣ) :
    (∀ z : ℂ, ‖z‖ < 1 → complexG u a z = 0) ↔ ¬ active u a := by sorry

end MobiusDigits
