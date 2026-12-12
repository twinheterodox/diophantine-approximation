module

public import SmoothConvergents.Rays
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Finset


def ShortAt (q r s : ℕ) (a b : ℤ) :=
  (a ≠ 0 ∨ b ≠ 0) ∧ a.natAbs ≤ q.sqrt ∧ b.natAbs ≤ q.sqrt ∧ Rel q r s a b

theorem parallel {a b c d e f : ℤ} (hne : c ≠ 0 ∨ d ≠ 0)
    (hh : a*d=b*c) (hk : c*f=d*e) : a*f=b*e := by
  rcases hne with h|h
  · apply mul_left_cancel₀ h;linear_combination a*hk + e*hh
  apply mul_left_cancel₀ h;linear_combination b*hk + f*hh

theorem escape (p r s : ℕ) (hp : Primes p r s) (a b : ℤ) (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ V : ℕ, ∀ v ≥ V, ∀ c d : ℤ, ShortAt (p^v) r s c d → a*d ≠ b*c := by
  obtain ⟨C,hC,hc⟩ := ray_bound hp a b hne
  refine ⟨C^2,?_⟩
  intro v hv c d hcd he
  obtain ⟨hn,hl,hr,h⟩ := hcd
  have hx : p^v ≤ C * (p^v).sqrt := by
    rcases hn with h1|h1
    · have h' := h.scale a
      rw [mul_comm c a,mul_comm d a,he] at h'
      exact (hc v c h1 h').trans (Nat.mul_le_mul_left C hl)
    have h' := h.scale b
    rw [mul_comm c b,mul_comm d b,← he] at h'
    exact (hc v d h1 h').trans (Nat.mul_le_mul_left C hr)
  have hu : C^2 < p^v := lt_of_le_of_lt hv
    ((Nat.lt_two_pow_self : v < 2^v).trans_le (Nat.pow_le_pow_left hp.1.two_le v))
  have hi := Nat.pow_le_pow_left hx 2
  rw [mul_pow,pow_two (p^v),pow_two (p^v).sqrt] at hi
  have hv' := hi.trans (Nat.mul_le_mul_left _ (Nat.sqrt_le _))
  exact (not_lt_of_ge hv') (Nat.mul_lt_mul_of_pos_right hu (by have := hp.1.pos;positivity))

theorem changes (p r s : ℕ) (hp : Primes p r s) (a b : ℕ → ℤ)
    (h : ∀ v, ShortAt (p^v) r s (a v) (b v)) (N : ℕ) :
    ∃ v ≥ N, a v*b (v+1) ≠ b v*a (v+1) := by
  by_contra! ht
  have he (v : ℕ) (hv : N ≤ v) : a N*b v=b N*a v := by
    induction v, hv using Nat.le_induction with
    | base => exact mul_comm ..
    | succ v hv ih => exact parallel (h v).1 ih (ht v hv)
  obtain ⟨V,hV⟩ := escape p r s hp _ _ (h N).1
  exact hV (max N V) (le_max_right ..) _ _ (h _) (he _ (le_max_left ..))

theorem independent (p r s : ℕ) (hp : Primes p r s) (N : ℕ) :
    ∃ v ≥ N, ∃ a b c d : ℤ, Rel (p^v) r s a b ∧ Rel (p^v) r s c d ∧
      a*d ≠ b*c ∧ a.natAbs ≤ (p^(v+1)).sqrt ∧ b.natAbs ≤ (p^(v+1)).sqrt ∧
      c.natAbs ≤ (p^(v+1)).sqrt ∧ d.natAbs ≤ (p^(v+1)).sqrt := by
  have h (v : ℕ) : ∃ a b : ℤ, ShortAt (p^v) r s a b :=
    short _ _ _ (pow_pos hp.1.pos _)
  choose a b hs using h
  obtain ⟨v,hv,he⟩ := changes p r s hp a b hs N
  have hl : (p^v).sqrt ≤ (p^(v+1)).sqrt :=
    Nat.sqrt_le_sqrt (Nat.pow_le_pow_right hp.1.pos (by omega))
  obtain ⟨_,ha,hb,hu⟩ := hs v
  obtain ⟨_,hc,hd,hw⟩ := hs (v+1)
  exact ⟨v,hv,a v,b v,a (v+1),b (v+1),hu,hw.reduce (hp.coprime.1.pow_right _)
    (hp.coprime.2.pow_right _) (pow_dvd_pow p (by omega)),he,ha.trans hl,hb.trans hl,hc,hd⟩

end SmoothConvergents
