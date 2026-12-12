module

public import FamilyGrowth.Comparison

@[expose] public section

namespace FamilyGrowth
open Finset

lemma root_lt {d : ℕ} {w : ℕ → ℕ} (hd : 0 < d) (hw : 0 < w 0)
    {c x : ℝ} (_hc : 1 < c) (hx : 1 < x)
    (hr : (c-1)^2 * poly d w c = w 0) (h : (w 0:ℝ) < (x-1)^2 * poly d w x) : c < x := by
  rcases lt_trichotomy c x with ht|rfl|ht
  · exact ht
  · exact False.elim (h.ne hr.symm)
  · linarith [cost_mono hd hw hx ht]

/-- Proposition 4.1. The comparison with the two earlier bases. -/
theorem roots (d : ℕ) (hd : 0 < d) (w : ℕ → ℕ)
    (hp : ∀ i < d, 0 < w i) (hw : ∀ i j, i ≤ j → j < d → w j ≤ w i)
    (c ψ ρ : ℝ) (hc : 1 < c) (hψ : 1 < ψ) (hρ : 1 < ρ)
    (hr : (c-1)^2 * poly d w c = w 0)
    (hψ' : ψ^d - ψ^(d-1) = 1)
    (hρ' : (ρ-1) * poly d w ρ = w 0 * ρ^(d-1)) :
    ((∀ i < d, w i = w 0) → c = ψ ∧ ρ = ψ) ∧
    (¬ (∀ i < d, w i = w 0) → ψ < c ∧ c < min ρ 2) := by
  have h0 := hp 0 hd
  have h1 : 0 < (w 0:ℝ) := by exact_mod_cast h0
  have hw' : ∀ i < d, w i ≤ w 0 := fun i hi => hw 0 i (by omega) hi
  have hψeq : (ψ-1)*ψ^(d-1) = 1 := by
    rw [sub_mul, one_mul, ← pow_succ', Nat.sub_add_cancel hd,hψ']
  have he : (ψ-1)^2 * ((w 0:ℝ)*∑ i ∈ range d, ψ^i) = w 0 := by
    rw [sq, mul_assoc, mul_left_comm (ψ-1) (w 0:ℝ), geom_at hd hψeq,
      mul_left_comm, hψeq,mul_one]
  obtain ⟨ho,ho'⟩ := old_bound hd h0 hw' hρ hρ'
  constructor
  · intro h
    rw [← constant_poly h] at he
    have hrho := ho'.mpr h
    constructor
    · rcases lt_trichotomy c ψ with ht|ht|ht
      · linarith [cost_mono hd h0 hc ht]
      · exact ht
      · linarith [cost_mono hd h0 hψ ht]
    · rcases lt_trichotomy ρ ψ with ht|ht|ht
      · linarith [threshold (d:=d) hρ ht]
      · exact ht
      · linarith [threshold (d:=d) hψ ht]
  intro hn
  have hs := mul_lt_mul_of_pos_left (poly_lt hw' hn (show 0 < ψ by linarith))
    (show 0 < (ψ-1)^2 by positivity)
  rw [he] at hs
  constructor
  · rcases lt_trichotomy ψ c with ht|rfl|ht
    · exact ht
    · linarith
    · linarith [cost_mono hd h0 hc ht]
  apply lt_min
  · apply root_lt hd h0 hc hρ hr
    have hlt := lt_of_le_of_ne ho (fun h => hn (ho'.mp h.symm))
    rw [sq, mul_assoc, hρ', mul_left_comm]
    exact lt_mul_of_one_lt_right h1 hlt
  · apply root_lt hd h0 hc (by norm_num) hr
    have hd1 : 1 < d := by
      by_contra! h
      apply hn
      intro i hi
      rw [show i = 0 by omega]
    norm_num
    exact poly_extra (by norm_num) hd hd1 (by omega) (hp 1 hd1)

end FamilyGrowth
