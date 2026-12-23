module
public import EBlocks.Concavity
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Real
open scoped Classical

def β (W s : ℕ) : ℝ := (629 - (⌊(1024:ℝ) * s / W⌋₊ : ℝ))/1024

variable {ι : Type} {I : Finset ι} {W B : ℕ} {h : ℕ → ℝ} {s : ι → ℕ}

theorem layers (hw : ∀ i ∈ I, s i ≤ W) :
    (∑ k ∈ range W, ((I.filter fun i => k < s i).card:ℝ)) =
      ∑ i ∈ I, (s i : ℝ) := by
  calc
    _ = ∑ k ∈ range W, ∑ i ∈ I, if k < s i then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro k _
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      have he : (range W).filter (fun k => k < s i) = range (s i) := by
        ext k
        simp only [mem_filter,mem_range]
        have := hw i hi
        omega
      rw [← sum_filter,he]
      simp

theorem mean_precision (hw : ∀ i ∈ I, s i ≤ W)
    (hs : ∀ k < W, (I.card:ℝ) - 0.251*h (k+1) ≤ (I.filter fun i => k < s i).card)
    (hc : DecreasingSteps h W) (hz : h 0 = 0)
    (hb : 3*B = W) (hl : 10000 ≤ W) (hr : h B = I.card) :
    0.623249 * W * I.card ≤ ∑ i ∈ I, (s i:ℝ) := by
  have hav := average_bound hc hz hb hl (by rw [hr]; positivity)
  rw [hr] at hav
  have hn := sum_le_sum (s := range W) (fun k hk => hs k (mem_range.mp hk))
  rw [layers hw,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at hn
  linarith

theorem rounding {i : ℕ} (hl : 0 < W) (hi : i ≤ W) :
    -395/1024 ≤ β W i ∧ β W i ≤ 629/1024 ∧
    629/1024 - (i:ℝ)/W ≤ β W i ∧ β W i ≤ 630/1024 - (i:ℝ)/W := by
  have ht : (0:ℝ) < W := by positivity
  have he : (i:ℝ)/W ≤ 1 := (div_le_one ht).mpr (by exact_mod_cast hi)
  let q := 1024*(i:ℝ)/W
  have h₁ : (⌊q⌋₊ : ℝ) ≤ q := Nat.floor_le (by unfold q; positivity)
  have h₂ := Nat.lt_floor_add_one q
  have h₃ := Nat.cast_nonneg (α := ℝ) ⌊q⌋₊
  have hq : q = 1024*((i:ℝ)/W) := by unfold q; ring
  change -395/1024 ≤ (629-(⌊q⌋₊:ℝ))/1024 ∧ _
  unfold β
  change _ ∧ (629-(⌊q⌋₊:ℝ))/1024 ≤ _ ∧ _ ≤ (629-(⌊q⌋₊:ℝ))/1024 ∧
    (629-(⌊q⌋₊:ℝ))/1024 ≤ _
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem negative_mean (hw : ∀ i ∈ I, s i ≤ W)
    (hs : ∀ k < W, (I.card:ℝ) - 0.251*h (k+1) ≤ (I.filter fun i => k < s i).card)
    (hc : DecreasingSteps h W) (hz : h 0 = 0)
    (hb : 3*B = W) (hl : 10000 ≤ W) (hr : h B = I.card) :
    (∑ i ∈ I, β W (s i)) ≤ -(I.card:ℝ)/128 := by
  have hp : 0 < W := by omega
  have hm := mean_precision hw hs hc hz hb hl hr
  have ha := sum_le_sum (s := I) (fun i hi => (rounding hp (hw i hi)).2.2.2)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_div] at ha
  have he : 0.623249 * (I.card:ℝ) ≤ (∑ i ∈ I, (s i : ℝ)) / W := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < W)]
    linarith
  linarith [Nat.cast_nonneg (α := ℝ) I.card]

theorem box_error {i : ℕ} {G x H T : ℝ} (hw : 0 < W) (hi : i ≤ W)
    (hg : 0 < G) (hg' : log G ≤ 0.611*T) (ht : 0 ≤ T) (hb : 1000*H ≤ T)
    (hx : |x| ≤ exp (3*H - (i:ℝ)*T/W)) :
    |G*x| ≤ exp (β W i*T) := by
  rw [abs_mul,abs_of_pos hg]
  apply (mul_le_mul_of_nonneg_left hx hg.le).trans
  rw [← exp_log hg,← exp_add]
  apply exp_le_exp.mpr
  have ht' := mul_le_mul_of_nonneg_right (rounding hw hi).2.2.1 ht
  rw [sub_mul,div_mul_eq_mul_div (i:ℝ)] at ht'
  linarith

end EBlocks
