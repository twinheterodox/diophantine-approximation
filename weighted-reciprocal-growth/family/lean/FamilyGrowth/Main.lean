module

public import Weighted.Indices
public import FamilyGrowth.Steps

@[expose] public section

namespace FamilyGrowth
open Finset Filter Real

/-- Theorem 1.2. General weights with polynomial size bounds. -/
theorem general (d : ℕ) (hd : 0 < d) (w : ℕ → ℕ)
    (hp : ∀ j < d, 0 < w j) (hw : ∀ i j, i ≤ j → j < d → w j ≤ w i)
    (c : ℝ) (hc : 1 < c) (hr : (c-1)^2 * (∑ j ∈ range d, (w j:ℝ)*c^j) = w 0)
    (a b : ℕ → ℕ) (ha : ∀ i, 0 < a i) (hm : Monotone a) (hb : ∀ i, 0 < b i)
    (η τ : ℝ) (hη : 0 ≤ η) (hgap : η < τ)
    (hb' : ∀ᶠ i : ℕ in atTop, (b i:ℝ) ≤ ((i:ℝ)+1)^η)
    (hx' : ∀ᶠ i : ℕ in atTop, ((i:ℝ)+1)^(1+τ) ≤ ∏ j ∈ range d, (a (i+j):ℝ)^w j)
    (hg : ∀ H : ℝ, ∃ᶠ i : ℕ in atTop, H < log (a i) / c^(i+1)) :
    Summable (fun i : ℕ => (b i:ℝ) / ∏ j ∈ range d, (a (i+j):ℝ)^w j) ∧
    Irrational (∑' i : ℕ, (b i:ℝ) / ∏ j ∈ range d, (a (i+j):ℝ)^w j) := by
  have hle (i : ℕ) : a i ≤ Weighted.denom d (step d w) a i := by
    rw [denom_eq hw]
    have he := Finset.single_le_prod (f := fun j => a (i+j)^w j)
      (fun j _ => Nat.succ_le_of_lt (pow_pos (ha _) _)) (mem_range.mpr hd)
    rw [Nat.add_zero] at he
    exact (Nat.le_self_pow (hp 0 hd).ne' _).trans he
  have hx : ∀ᶠ i : ℕ in atTop, ((i:ℝ)+1)^(1+τ) ≤
      (Weighted.denom d (step d w) a i:ℝ) := by
    simpa [denom_eq hw] using hx'
  have h := Weighted.irrational_blocks d (step d w) a c ha hc hm b hb
    (root_step hw hd hc hr) hη hgap hb' hx (Weighted.large_terms ha hc hg _ hle)
  have s := Weighted.series_sum _ _ hgap hb' hx
  unfold Weighted.term at s h
  simpa [denom_eq hw] using And.intro s h

/-- Theorem 1.1. Unit numerators for total weight at least two. -/
theorem strict (d : ℕ) (hd : 0 < d) (w : ℕ → ℕ)
    (hp : ∀ j < d, 0 < w j) (hw : ∀ i j, i ≤ j → j < d → w j ≤ w i)
    (hs : 2 ≤ ∑ j ∈ range d, w j)
    (c : ℝ) (hc : 1 < c) (hr : (c-1)^2 * (∑ j ∈ range d, (w j:ℝ)*c^j) = w 0)
    (a : ℕ → ℕ) (ha : ∀ i, 0 < a i) (hm : StrictMono a)
    (hg : ∀ H : ℝ, ∃ᶠ i : ℕ in atTop, H < log (a i) / c^(i+1)) :
    Irrational (∑' i : ℕ, 1 / ∏ j ∈ range d, (a (i+j):ℝ)^w j) := by
  have hx : ∀ᶠ i : ℕ in atTop, ((i:ℝ)+1)^(1+(1:ℝ)) ≤ ∏ j ∈ range d, (a (i+j):ℝ)^w j := by
    refine Eventually.of_forall fun i => ?_
    rw [show 1+(1:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    apply le_trans (pow_le_pow_right₀ (by simp : (1:ℝ) ≤ (i:ℝ)+1) hs)
    rw [← prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (Weighted.index_le ha hm i).trans (hm.monotone (Nat.le_add_right i j))
  simpa using (general d hd w hp hw c hc hr a (fun _ => 1) ha hm.monotone
    (fun _ => by decide) 0 1 le_rfl (by norm_num) (by simp) hx hg).2

end FamilyGrowth
