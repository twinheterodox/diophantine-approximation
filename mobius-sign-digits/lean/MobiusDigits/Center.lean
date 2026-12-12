module

public import MobiusDigits.Separation
public import MobiusDigits.Neighbors

@[expose] public section
noncomputable section
namespace MobiusDigits
open Filter Finset
open scoped Topology

variable {K : Type} [Field K] [CharZero K] {I : Type} {m M : ℕ}

def digit {m : ℕ} (u : ℕ → ℤ) (a : (ZMod m)ˣ) (r j : ℕ) : ℤ :=
  if r ∣ j ∧ ((j/r : ℕ) : ZMod m) = a.val then arith u (j/r) else 0

def combo (s : Finset I) (u : I → ℕ → ℤ) (a : I → (ZMod m)ˣ)
    (r : I → ℕ) (c : I → K) (j : ℕ) : K :=
  ∑ i ∈ s, c i * digit (u i) (a i) (r i) j

theorem select_center [NeZero m] (hM : 0 < M) (a : (ZMod m)ˣ) (u : I → ℕ → ℤ)
    (t : I) (s : Finset I) (ht : t ∈ s) (hu : ∀ i ∈ s, i ≠ t → ∃ j > 0, u t j ≠ u i j)
    (hv : valid (u t)) (ha : active (u t) a) (c : I → K) (hc : c t ≠ 0) :
    ∃ n e : ℕ, eligible M a n ∧ 0 < e ∧
      (∑ i ∈ s, c i * ((arith (u i) n * u i e : ℤ):K)) ≠ 0 := by
  obtain ⟨j,hj,hjt⟩ := hv.2.2.2
  obtain ⟨n,hn,hnm,hna,hnu⟩ := (supported_iff hv hM a).mp ha
  by_contra! H
  refine hnu (eliminate hM a u t s ht hu (fun i => c i * (u i j:K))
    (mul_ne_zero hc (Int.cast_ne_zero.mpr hjt)) ?_ n ⟨hn,hnm,hna⟩)
  intro x hx
  rw [← H x j hx hj]
  exact sum_congr rfl fun i _ => by rw [Int.cast_mul];ring

omit [CharZero K] in
theorem center_value (s : Finset I) (u : I → ℕ → ℤ) (a : I → (ZMod m)ˣ)
    (r : I → ℕ) (c : I → K) (t : I) (hr : 0 < r t)
    (hmin : ∀ i ∈ s, r t ≤ r i) (hd : ∀ i ∈ s, r i ∣ M) {n : ℕ} (hn : eligible M (a t) n) :
    combo s u a r c (r t*n) =
      ∑ i ∈ s.filter (fun i => r i = r t ∧ a i = a t), c i * (arith (u i) n:K) := by
  rw [sum_filter,combo]
  refine sum_congr rfl fun i hi => ?_
  by_cases hri : r i = r t
  · simp [digit,hri,Nat.mul_div_cancel_left _ hr,hn.2.2,Units.val_inj,eq_comm,mul_ite]
  · have hnd : ¬ r i ∣ r t*n := by
      intro h
      have hc := hn.2.1.symm.coprime_dvd_left (hd i hi)
      exact hri (Nat.le_antisymm (Nat.le_of_dvd hr (hc.dvd_mul_right.mp h)) (hmin i hi))
    simp [digit,hnd,hri]

omit [CharZero K] in
theorem kills_neighbor {A e L p : ℕ} (s : Finset I) (u : I → ℕ → ℤ)
    (a : I → (ZMod m)ˣ) (r : I → ℕ) (c : I → K) (hd : ∀ i ∈ s, r i ∣ M)
    (z : I → ℕ) (hz : ∀ i ∈ s, 0 < z i ∧ u i (z i) = 0)
    (h : ∀ j : ℕ, A*p^e ≤ j + L → j ≤ A*p^e + L → j ≠ A*p^e →
       ∀ k ∈ s.image z, ∀ r : ℕ, r ∣ M → r ∣ j →
       ∃ q : ℕ, q.Prime ∧ (j/r).factorization q = k)
    (j : ℕ) (hj : A*p^e ≤ j + L) (hj' : j ≤ A*p^e + L) (hn : j ≠ A*p^e) :
    combo s u a r c j = 0 := by
  refine sum_eq_zero fun i hi => ?_
  unfold digit
  split
  · next he =>
    obtain ⟨q,hq,hf⟩ := h j hj hj' hn (z i) (mem_image_of_mem z hi) (r i) (hd i hi) he.1
    rw [zero_of_factor _ hq (hz i hi).1 hf (hz i hi).2,Int.cast_zero,mul_zero]
  · simp

end MobiusDigits
