module

public import FamilyGrowth.Roots

@[expose] public section

namespace FamilyGrowth
open Finset

/-- Equality in the product estimate forces the original profile to be constant. -/
lemma flat_profile {d k : ℕ} {w : ℕ → ℕ} (hp : ∀ i < d, 0 < w i)
    (hw : ∀ i j, i ≤ j → j < d → w j ≤ w i) (hd : 0 < d)
    (he : ∀ x, poly d w x = w 0 * ∑ i ∈ range k, x^i) : ∀ i < d, w i = w 0 := by
  have hw0 := hp 0 hd
  have hdk : d ≤ k := by
    by_contra! h
    let x := (w 0:ℝ)+1
    have hx : 0 < x := by unfold x; positivity
    have hl : x^k ≤ poly d w x := by
      have h1 : (1:ℝ) ≤ w k := by exact_mod_cast hp k h
      refine (le_mul_of_one_le_left (pow_nonneg hx.le k) h1).trans ?_
      exact single_le_sum (f:=fun i => (w i:ℝ)*x^i) (fun i _ => by positivity) (mem_range.mpr h)
    rw [he, show (w 0:ℝ) = x-1 by unfold x; ring,mul_geom_sum] at hl
    linarith
  by_contra h
  have hlt := poly_lt (fun i hi => hw 0 i (Nat.zero_le _) hi) h (show (0:ℝ)<1 by norm_num)
  rw [he] at hlt
  exact hlt.not_ge (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (range_mono hdk) (fun _ _ _ => by positivity)) (by positivity))

/-- Proposition 4.2. The bound works for any common upper bound m on the vᵢ,
in particular their maximum. -/
theorem products (d : ℕ) (hd : 0 < d) (w : ℕ → ℕ)
    (hp : ∀ i < d, 0 < w i) (hw : ∀ i j, i ≤ j → j < d → w j ≤ w i)
    (c : ℝ) (_hc : 1 < c) (hr : (c-1)^2 * poly d w c = w 0)
    (k g : ℕ) (hk : 0 < k) (v q : ℕ → ℕ)
    (h0 : v 0 * q 0 = w 0) (hq : 0 < q g)
    (hfac : ∀ x : ℝ, poly d w x = poly k v x * poly (g+1) q x)
    (m : ℕ) (hm : ∀ i < k, v i ≤ m)
    (ρ : ℝ) (hρ : 1 < ρ) (hold : (ρ-1)*poly k v ρ = m * ρ^(k-1)) :
    c ≤ ρ ∧ (c = ρ → g = 0 ∧ (∀ i < k, v i = m) ∧ ∀ i < d, w i = w 0) := by
  have hw0 := hp 0 hd
  have hvq : 0 < v 0 * q 0 := h0.symm ▸ hw0
  have hv0 : 0 < v 0 := Nat.pos_of_ne_zero fun h => by simp [h] at hvq
  have hm0 := hv0.trans_le (hm 0 hk)
  have hm1 : (0:ℝ) < m := by exact_mod_cast hm0
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨ht,hiff⟩ := old_bound hk hm0 hm hρ hold
  have eq : (ρ-1)^2 * poly d w ρ =
      (ρ-1)*ρ^(k-1) * ((m:ℝ) * poly (g+1) q ρ) := by
    rw [hfac]
    linear_combination (ρ-1) * poly (g+1) q ρ * hold
  have he : (w 0:ℝ) = v 0 * (q 0:ℝ) := by exact_mod_cast h0.symm
  have hg := poly_zero (Nat.succ_pos g) q hρ0.le
  have hv : (v 0:ℝ) ≤ m := by exact_mod_cast hm 0 hk
  have hle : (w 0:ℝ) ≤ (m:ℝ) * poly (g+1) q ρ := by
    rw [he]
    exact mul_le_mul hv hg (by positivity) hm1.le
  have hpos := lt_of_lt_of_le (show (0:ℝ) < w 0 by exact_mod_cast hw0) hle
  have hb := le_mul_of_one_le_left hpos.le ht
  constructor
  · by_contra! h
    linarith [cost_mono hd hw0 hρ h]
  rintro rfl
  have ht' : (c-1)*c^(k-1) = 1 := by
    apply le_antisymm _ ht
    by_contra! hh
    linarith [lt_mul_of_one_lt_left hpos hh]
  have hv' := hiff.mp ht'
  have hg0 : g = 0 := by
    by_contra hh
    have hg' := poly_extra hρ0 (Nat.succ_pos g) (Nat.lt_succ_self g)
      (Nat.pos_of_ne_zero hh) hq
    have hlt := mul_lt_mul_of_pos_left hg' hm1
    have hh' := mul_le_mul_of_nonneg_right hv (show (0:ℝ) ≤ q 0 by positivity)
    linarith
  refine ⟨hg0,hv',flat_profile (k:=k) hp hw hd ?_⟩
  intro x
  rw [hfac,hg0,constant_poly hv',he,hv' 0 hk]
  simp [poly]
  ring

end FamilyGrowth
