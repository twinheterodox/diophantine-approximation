module
public import EBlocks.Imports
@[expose] public section
noncomputable section
namespace EBlocks
open Finset

/-- Summing the weighted predecessor inequalities telescopes. -/
theorem weighted_boundary (a : ℕ → ℕ) (j d : ℕ)
    (prev : ∀ i < j, (i+1)*a (i+1) ≤ (i+d)*a i) :
    j * (∑ i ∈ range (j+1), a i) ≤ (j+d) * (∑ i ∈ range j, a i) := by
  have h : j * a j ≤ d * (∑ i ∈ range j, a i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := ih fun i hi => prev i (by omega)
      rw [sum_range_succ,Nat.mul_add]
      exact (prev j (by omega)).trans (by rw [Nat.add_mul]; omega)
  rw [sum_range_succ,Nat.mul_add,Nat.add_mul]
  omega

theorem two_caps {r d p t q : ℕ} (hd : 0 < d) (hp : 0 < p)
    (hy : 3*d*r ≤ (3*d+d)*t) (hx : 1000*p*t ≤ (1000*p+p)*q) :
    749*r ≤ 1000*q := by
  have h₁ : 3*r ≤ 4*t := by
    apply Nat.le_of_mul_le_mul_left _ hd
    convert hy using 1 <;> ring
  have h₂ : 1000*t ≤ 1001*q := by
    apply Nat.le_of_mul_le_mul_left _ hp
    convert hx using 1 <;> ring
  omega

def DecreasingSteps (h : ℕ → ℝ) (W : ℕ) : Prop :=
  ∀ i j, i ≤ j → j < W → h (j+1)-h j ≤ h (i+1)-h i

variable {W B : ℕ} {h : ℕ → ℝ}

theorem support_line (hc : DecreasingSteps h W) (hb : B < W) (i : ℕ) (hi : i ≤ W) :
    h i ≤ h B + ((i:ℝ)-B)*(h (B+1)-h B) := by
  rcases le_total B i with hbi | hib
  · induction i, hbi using Nat.le_induction with
    | base => simp
    | succ i hbi ih =>
      have e := hc B i hbi hi
      specialize ih (by omega)
      push_cast
      linarith
  · clear hi
    induction hib using Nat.decreasingInduction with
    | self => simp
    | of_succ i hl ih =>
      have e := hc i B hl.le hb
      push_cast at ih
      linarith

theorem sum_indices (W : ℕ) :
    (∑ i ∈ range W, ((i : ℝ)+1)) = W*(W+1:ℝ)/2 := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

/-- The average dimension is controlled by the dimension at one third. -/
theorem average_bound (hc : DecreasingSteps h W) (hz : h 0 = 0)
    (hb : 3*B = W) (hw : 10000 ≤ W) (hr : 0 ≤ h B) :
    (∑ i ∈ range W, h (i+1)) ≤ 1.501*W*h B := by
  have hbw : B < W := by omega
  let m := h (B+1)-h B
  have h0 := support_line hc hbw 0 (by omega)
  rw [hz,Nat.cast_zero] at h0
  have hs : (∑ i ∈ range W, h (i+1)) ≤
      ∑ i ∈ range W, (h B + (((i:ℝ)+1)-B)*m) := by
    apply sum_le_sum
    intro i hi
    simpa [m] using support_line hc hbw (i+1) (mem_range.mp hi)
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,sum_indices,sum_const,sum_const,card_range,
    nsmul_eq_mul,nsmul_eq_mul] at hs
  have hb' : (3:ℝ)*B = W := by exact_mod_cast hb
  have hw' : (10000:ℝ) ≤ W := by exact_mod_cast hw
  have hm : B*m ≤ h B := by unfold m; linarith
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ ((W:ℝ)+3)/2 by positivity)
  rw [← hb'] at hw' hm' hs ⊢
  linarith [mul_le_mul_of_nonneg_right hw' hr]

end EBlocks
