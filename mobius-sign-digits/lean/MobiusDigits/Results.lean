module

public import MobiusDigits.Signs
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace MobiusDigits
open Filter Finset
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {I : Type}
variable {ι : K →+* ℝ} {β : K} {m : ℕ} [NeZero m]

theorem vanishes (u : ℕ → ℤ) (hu : valid u) (a : (ZMod m)ˣ) :
    (∀ z : ℝ, |z| < 1 → G u a z = 0) ↔ ¬ active u a := by
  constructor
  · intro hz ha
    apply outside two_pisot ({()} : Finset Unit) (by simp) (fun _ => u) (fun _ => a) (fun _ => 1)
      (fun _ => 1) (fun _ _ => hu) (fun _ _ => ha) (fun _ _ => one_pos) (fun _ _ => one_ne_zero)
      (fun _ _ _ _ _ _ _ => Subsingleton.elim _ _) 0
    simp [hz (2:ℝ)⁻¹ (by norm_num)]
  · intro hn z _
    refine Eq.trans (tsum_congr (g := fun _ : ℕ => (0:ℝ)) ?_) tsum_zero
    intro n
    split
    · next he =>
      have h : arith u n = 0 := Classical.byContradiction fun h => hn (supported hu h he)
      rw [h,Int.cast_zero,zero_mul]
    · rfl

theorem signs (hβ : Pisot ι β) (s : Finset I) (a : I → (ZMod m)ˣ)
    (r : I → ℕ) (hr : ∀ i ∈ s, 0 < r i)
    (hd : ∀ i ∈ s, ∀ j ∈ s, r i = r j → a i = a j → i = j)
    (p q : I → K) (b : K) (he : ι b + (∑ i ∈ s,
      (ι (p i) * signSeries (a i) 1 ((ι β)⁻¹^(r i)) +
        ι (q i) * signSeries (a i) (-1) ((ι β)⁻¹^(r i)))) = 0) :
    b = 0 ∧ ∀ i ∈ s, p i = 0 ∧ q i = 0 := by
  classical
  let c (x : I × Bool) := if x.2 then p x.1 + q x.1 else p x.1 - q x.1
  have h := independence hβ (s ×ˢ (univ : Finset Bool)) (fun x => pm x.2) (fun x => a x.1)
    (fun x => r x.1) c (fun _ _ => pm_valid _) (fun _ _ => pm_active _ _)
    (fun x hx => hr x.1 (mem_product.mp hx).1)
    (fun x hx y hy h₁ h₂ h₃ => Prod.ext
      (hd x.1 (mem_product.mp hx).1 y.1 (mem_product.mp hy).1 h₁ h₂) (pm_injective h₃)) (2*b)
  have ht : ι (2*b) + (∑ x ∈ s ×ˢ (univ : Finset Bool),
      ι (c x) * G (pm x.2) (a x.1) ((ι β)⁻¹^(r x.1))) = 0 := by
    rw [sum_product,map_mul,map_ofNat]
    have eq := congrArg (fun v : ℝ => 2*v) he
    simp only [mul_add,mul_sum,mul_zero] at eq
    refine Eq.trans ?_ eq
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hz : |(ι β)⁻¹^(r i)| < 1 := by
      have hp := zero_lt_one.trans hβ.1
      rw [abs_of_pos (by positivity)]
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hβ.1) (hr i hi).ne'
    obtain ⟨h₁,h₂⟩ := coordinates (a i) hz
    simp only [Fintype.sum_bool,c,ite_true,Bool.false_eq_true,ite_false,map_add,map_sub,h₁,h₂]
    ring
  obtain ⟨hb,hc⟩ := h ht
  refine ⟨(mul_eq_zero.mp hb).resolve_left two_ne_zero,fun i hi => ?_⟩
  have hp : p i + q i = 0 := hc (i,true) (mem_product.mpr ⟨hi,mem_univ _⟩)
  have hq : p i - q i = 0 := hc (i,false) (mem_product.mpr ⟨hi,mem_univ _⟩)
  rw [sub_eq_zero.mp hq] at hp ⊢
  have heq : q i = 0 := (mul_eq_zero.mp (show 2*q i = 0 by rw [two_mul,hp])).resolve_left two_ne_zero
  exact ⟨heq,heq⟩

def binary (ε : ℤ) : ℝ :=
  ∑' n : ℕ, if ArithmeticFunction.moebius n = ε then (2:ℝ)⁻¹ ^ n else 0

theorem binary_independent (p q b : ℚ) (he : (b:ℝ) + ((p:ℝ) * binary 1 + (q:ℝ) * binary (-1)) = 0) :
    b = 0 ∧ p = 0 ∧ q = 0 := by
  have heq (ε : ℤ) : signSeries (1 : (ZMod 1)ˣ) ε (2:ℝ)⁻¹ = binary ε := by
    unfold signSeries binary
    exact tsum_congr fun n => by simp [Subsingleton.elim (n:ZMod 1) (1:ZMod 1)]
  have h := signs two_pisot ({()} : Finset Unit) (fun _ => (1 : (ZMod 1)ˣ)) (fun _ => 1)
    (fun _ _ => one_pos) (fun _ _ _ _ _ _ => Subsingleton.elim _ _) (fun _ => p) (fun _ => q) b
      (by simpa [heq] using he)
  exact ⟨h.1,h.2 () (mem_singleton_self _)⟩

theorem binary_difference (t : ℚ) : Irrational (binary 1 - (t:ℝ) * binary (-1)) := by
  rintro ⟨b,hb⟩
  apply one_ne_zero ((binary_independent 1 (-t) (-b) ?_).2.1)
  push_cast
  linarith

end MobiusDigits
