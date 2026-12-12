module

public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Weighted
open Filter Finset
open scoped Topology

/-- A witness far beyond n can be used as a fresh starting index. -/
lemma far_control {c M : ℝ} (hc : 1 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2*n < k →
      M * ((k:ℝ)+1) * c^n ≤ c^k := by
  have hc0 : 0 < c := by linarith
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 1 hc).const_mul (3*|M|)
  rw [mul_zero] at hlim
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
  filter_upwards [eventually_ge_atTop N] with n hn k hk
  have hd := hN (k-n) (by omega)
  simp only [pow_one, ← mul_div_assoc, div_lt_iff₀ (pow_pos hc0 _), one_mul] at hd
  have he : (k:ℝ) + 1 ≤ 3 * ((k - n : ℕ) : ℝ) := by
    exact_mod_cast (show k + 1 ≤ 3 * (k - n) by omega)
  have h : M * ((k:ℝ)+1) ≤ c^(k-n) := calc
    _ ≤ |M| * (3 * ((k - n : ℕ) : ℝ)) :=
      mul_le_mul (le_abs_self _) he (by positivity) (abs_nonneg _)
    _ ≤ _ := by linarith
  exact (mul_le_mul_of_nonneg_right h (pow_nonneg hc0.le n)).trans_eq
    (by rw [← pow_add, Nat.sub_add_cancel (by omega)])

theorem growth_bound (E F W : ℕ → ℝ) (c A K : ℝ) (hc : 1 < c)
    (hA : 0 ≤ A) (hK : 0 < K) (hm : Monotone F)
    (he : ∀ n, E n ≤ W n) (hw : ∀ n, W n ≤ A * ((n:ℝ)+1) * F n)
    (hid : ∀ n, W (n+1) - c * W n = F n - E n)
    (hwit : ∀ᶠ n in atTop, ∃ k ≥ n, F k ≤ E n + K * ((k:ℝ)+1) ∧
      F k ≤ K * (E n + 1)) :
    ∃ H : ℝ, ∀ᶠ R : ℕ in atTop, F R ≤ H * c^R := by
  classical
  have hc0 : 0 < c := by linarith
  let L := 4*K/(c-1)
  have hL : 0 < L := div_pos (by positivity) (by linarith)
  have hLc : L*(c-1) = 4*K := div_mul_cancel₀ _ (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((hwit.and (far_control (M := 2*A*K + L) hc)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (L/K))))
  let B := max 1 ((W N + L*N) / c^N)
  have hB : 1 ≤ B := le_max_left ..
  have hB0 : 0 < B := by linarith
  let good (n : ℕ) := W n + L*n ≤ B * c^n
  have hstart : good N := (div_le_iff₀ (pow_pos hc0 N)).mp (le_max_right ..)
  refine ⟨2*K*B, ?_⟩
  filter_upwards [eventually_ge_atTop N] with R hR
  let s := (Icc N R).filter good
  have hs : s.Nonempty := ⟨N,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hR⟩,hstart⟩⟩
  let n := s.max' hs
  obtain ⟨hn,hg⟩ := mem_filter.mp (show n ∈ s from max'_mem ..)
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hn
  obtain ⟨⟨⟨k,hkn,hk,hk'⟩,hfar⟩,hnL⟩ := hN n hlo
  change L/K ≤ (n:ℝ) at hnL
  change W n + L*(n:ℝ) ≤ B * c^n at hg
  have hone : 1 ≤ B * c^n := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hc.le)
  have ht : F k ≤ 2*K*(B*c^n) := by
    have h : E n+1 ≤ 2*(B*c^n) := by nlinarith [he n, Nat.cast_nonneg (α:=ℝ) n]
    linarith [mul_le_mul_of_nonneg_left h hK.le]
  by_cases hr : R ≤ k
  · refine (hm hr).trans (ht.trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc.le hhi) (by positivity)
  have hmax (i : ℕ) (hi : n < i) (hi' : i ≤ R) (gi : good i) : False :=
    hi.not_ge (le_max' s i (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hi'⟩,gi⟩))
  by_cases h : 2*n < k
  · exfalso
    apply hmax k (by omega) (by omega)
    calc
      W k + L*(k:ℝ) ≤ A*((k:ℝ)+1)*(2*K*(B*c^n)) + L*(((k:ℝ)+1)*(B*c^n)) := by
        apply add_le_add ((hw k).trans (mul_le_mul_of_nonneg_left ht (by positivity)))
        exact mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) hone))
          hL.le
      _ = B * ((2*A*K+L)*((k:ℝ)+1)*c^n) := by ring
      _ ≤ B * c^k := mul_le_mul_of_nonneg_left (hfar k h) hB0.le
  exfalso
  apply hmax (n+1) (by omega) (by omega)
  have hnk : (k:ℝ)+1 ≤ 2*(n:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right (not_lt.mp h) 1
  have hL' := (div_le_iff₀ hK).mp hnL
  change W (n+1) + L*((n+1:ℕ):ℝ) ≤ B*c^(n+1)
  rw [pow_succ,Nat.cast_add,Nat.cast_one]
  have hn1 : (1:ℝ) ≤ n := by
    have : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity : 0 < L/K) hnL
    exact_mod_cast Nat.succ_le_of_lt (show 0 < n by exact_mod_cast this)
  linarith [hid n, hm hkn, mul_le_mul_of_nonneg_left hnk hK.le,
    mul_le_mul_of_nonneg_left hg hc0.le, congrArg (fun x => x*(n:ℝ)) hLc,
    mul_le_mul_of_nonneg_left hn1 hK.le]

end Weighted
