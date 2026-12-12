module

public import Weighted.Growth
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace Weighted
open Finset Filter

def term (b x : ℕ → ℕ) (i : ℕ) : ℝ := (b i : ℝ) / (x i : ℝ)
def majorant (p : ℝ) (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)^p

lemma majorant_sum {p : ℝ} (hp : 1 < p) : Summable (majorant p) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp)
  unfold majorant; simpa only [Nat.cast_add,Nat.cast_one] using h

lemma series_sum (b x : ℕ → ℕ) {η τ : ℝ} (hgap : η < τ)
    (hb : ∀ᶠ i : ℕ in atTop, (b i:ℝ) ≤ ((i:ℝ)+1)^η)
    (hx : ∀ᶠ i : ℕ in atTop, ((i:ℝ)+1)^(1+τ) ≤ (x i:ℝ)) :
    Summable (term b x) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hb.and hx)
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le (fun i => by unfold term; positivity) ?_
    ((summable_nat_add_iff N).mpr (majorant_sum (show 1 < 1+τ-η by linarith)))
  intro i
  obtain ⟨h1,h2⟩ := hN (i+N) (by omega)
  unfold term majorant
  rw [Real.rpow_sub (by positivity), one_div, inv_div]
  gcongr

/-- Positivity prevents a rational sum from agreeing with any partial sum. -/
lemma rational_lower (b x D : ℕ → ℕ) (hb : ∀ i, 0 < b i) (hx : ∀ i, 0 < x i)
    (hd : ∀ n, 0 < D n) (hdiv : ∀ n i, i < n → x i ∣ D n)
    (hs : Summable (term b x)) (z : ℚ) (hz : (z:ℝ) = ∑' i, term b x i) (n : ℕ) :
    1 ≤ (z.den:ℝ) * D n * ∑' i, term b x (i+n) := by
  have hn : (0:ℝ) < z.den := by exact_mod_cast z.den_pos
  have hp : ∀ i, 0 < term b x i := fun i =>
    div_pos (by exact_mod_cast hb i) (by exact_mod_cast hx i)
  have ht : 0 < ∑' i, term b x (i+n) :=
    ((summable_nat_add_iff n).mpr hs).tsum_pos (fun i => (hp _).le) 0 (hp _)
  have hq : (0:ℝ) < D n := by exact_mod_cast hd n
  let g (i : ℕ) := (D n / x i) * b i
  have he : (D n:ℝ) * ∑ i ∈ range n, term b x i = ((∑ i ∈ range n, g i : ℕ):ℝ) := by
    rw [mul_sum,Nat.cast_sum]
    refine sum_congr rfl (fun i hi => ?_)
    have hk : (0:ℝ) < x i := by exact_mod_cast hx i
    have hh : ((D n / x i : ℕ) : ℝ) * x i = D n := by
      exact_mod_cast Nat.div_mul_cancel (hdiv n i (mem_range.mp hi))
    unfold term g
    rw [Nat.cast_mul, ← mul_div_assoc, div_eq_iff hk.ne']
    linear_combination -(b i:ℝ) * hh
  let s : ℤ := z.num * D n - z.den * (∑ i ∈ range n, g i)
  have hval : (z.den:ℝ) * D n * ∑' i, term b x (i+n) = (s:ℝ) := by
    have h1 := hs.sum_add_tsum_nat_add n
    rw [← hz, Rat.cast_def, eq_div_iff hn.ne'] at h1
    unfold s
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    linear_combination (D n:ℝ) * h1 - (z.den:ℝ) * he
  have hpos : 0 < (s:ℝ) := by rw [← hval]; positivity
  have hs' : 0 < s := by exact_mod_cast hpos
  rw [hval]
  exact_mod_cast (show (1:ℤ) ≤ s by omega)

lemma witness_index (t v : ℕ → ℝ) (hv : Summable v) (ht : Summable t)
    (hv0 : ∀ i, 0 ≤ v i) (q d : ℝ) (hd : 0 < d)
    (n : ℕ) (hl : 1 ≤ q*d*(∑' i, t (i+n))) (hT : 0 < ∑' i, t (i+n)) :
    ∃ k ≥ n, v k < (q * (∑' i, v i) + 1) * d * t k := by
  by_contra! h
  let C := (q * (∑' i, v i) + 1) * d
  have hsum : ∑' i, C * t (i+n) ≤ ∑' i, v i := by
    apply Summable.tsum_le_tsum_of_inj (fun i => i+n) (fun _ _ he => Nat.add_right_cancel he)
      (fun i _ => hv0 i) (fun i => h (i+n) (by omega))
      (((summable_nat_add_iff n).mpr ht).mul_left C) hv
  rw [tsum_mul_left] at hsum
  unfold C at hsum
  have hx := mul_le_mul_of_nonneg_left hl (show 0 ≤ ∑' i, v i from tsum_nonneg hv0)
  linarith [mul_pos hd hT]

end Weighted
