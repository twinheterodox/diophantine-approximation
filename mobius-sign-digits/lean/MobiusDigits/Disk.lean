module

public import MobiusDigits.Results

@[expose] public section
noncomputable section
namespace MobiusDigits
open Filter Finset
open scoped Topology

def complexG {m : ℕ} (u : ℕ → ℤ) (a : (ZMod m)ˣ) (z : ℂ) :=
  ∑' n : ℕ, if (n:ZMod m) = a.val then (arith u n:ℂ) * z^n else 0

theorem disk {m : ℕ} [NeZero m] (u : ℕ → ℤ) (hu : valid u) (a : (ZMod m)ˣ) :
    (∀ z : ℂ, ‖z‖ < 1 → complexG u a z = 0) ↔ ¬ active u a := by
  constructor
  · intro hz
    refine (vanishes u hu a).mp fun z h => ?_
    have h' : ‖(z:ℂ)‖ < 1 := by simpa using h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero,← hz _ h',G,Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    split <;> simp
  · intro hn z _
    refine Eq.trans (tsum_congr (g := fun _ : ℕ => (0:ℂ)) ?_) tsum_zero
    intro n
    split
    · next he =>
      have h : arith u n = 0 := Classical.byContradiction fun h => hn (supported hu h he)
      rw [h,Int.cast_zero,zero_mul]
    · rfl

end MobiusDigits
