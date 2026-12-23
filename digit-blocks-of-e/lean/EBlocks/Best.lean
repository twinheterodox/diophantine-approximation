module
public import EBlocks.Masks
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {G : Matrix ι ι ℤ} {a : ι → ℕ} {β : ι → ℝ}
  {B T : ℝ} {m : ℕ}

def gain (G : Matrix ι ι ℤ) (β : ι → ℝ) (S : Submodule ℚ (ι → ℚ)) : ℤ :=
  score (tier G β) (fun _ => 1) S

def Best (G : Matrix ι ι ℤ) (a : ι → ℕ) (β : ι → ℝ) (S : Submodule ℚ (ι → ℚ)) : Prop :=
  splitSpace (blockMap a) S ∧ 0 < gain G β S ∧
    ∀ R, splitSpace (blockMap a) R → gain G β R ≤ gain G β S

theorem unique_best (h : PadeData G a β B T) : ∃! S, Best G a β S := by
  obtain ⟨hu,_,_,_,_,_,hw,hm⟩ := h
  apply extremal (tier G β) (fun _ => 1) (blockMap a)
  rw [finrank_pi]
  exact (tier_cost G hw).trans_lt (units_sum (by omega) hw hm)

/-- Use an integral multiple of 2048 U as order, avoiding rounding of each row. -/
def orderAt (U m : ℕ) := 2048*U*m

def vanishing (U m : ℕ) (b : ℝ) := m + unitsOf b * (2*U*m)

theorem gain_gap {S R : Submodule ℚ (ι → ℚ)} (h : PadeData G a β B T) (hs : Best G a β S)
    (hr : splitSpace (blockMap a) R) (hm : 64 * Fintype.card ι ^ 2 ≤ m)
    {v : ℕ} (hl : 16 * ((m:ℤ)*gain G β S - v) ≤ m)
    (hu : (v:ℤ) ≤ (m:ℤ)*gain G β R + 2*(Fintype.card ι:ℤ)^2) :
    R = S ∧ 8*((Fintype.card ι:ℤ) + (m:ℤ)*gain G β R - v + 2*(Fintype.card ι:ℤ)^2) ≤ m := by
  have hcard := h.1
  have hn : 0 < m := by
    have : 0 < Fintype.card ι := by omega
    exact lt_of_lt_of_le (by positivity) hm
  have hm' : 64*(Fintype.card ι:ℤ)^2 ≤ m := by exact_mod_cast hm
  have hu' : (Fintype.card ι:ℤ) ≤ (Fintype.card ι:ℤ)^2 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ (Fintype.card ι:ℤ) by omega) (show 1 ≤ 2 by decide)
  have he : gain G β R = gain G β S := by
    apply le_antisymm (hs.2.2 R hr)
    by_contra! hc
    have hp := mul_le_mul_of_nonneg_left (show gain G β R + 1 ≤ gain G β S by omega)
      (Int.natCast_nonneg m)
    linarith
  have hbest : Best G a β R := ⟨hr,hs.2.1.trans_eq he.symm,fun A ha => (hs.2.2 A ha).trans_eq he.symm⟩
  refine ⟨(unique_best h).unique hbest hs,?_⟩
  rw [he]
  linarith

end EBlocks
