module
public import EBlocks.Morse
@[expose] public section
noncomputable section
namespace EBlocks
open Filter Real
open scoped Classical

theorem elementary_bound {b : ℕ} (hb : 2 ≤ b) (n : ℕ)
    (hs : log (log n) ≤ 100000) :
    (n : ℝ) * log (log n) / 100000 < complexity b (Real.exp 1) n := by
  have h := morse_hedlund hb e_transcendental.irrational n
  have h' : (n : ℝ) < complexity b (Real.exp 1) n := by exact_mod_cast h
  refine lt_of_le_of_lt ?_ h'
  linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]

/-- Round up on the mesh 1/32, including the threshold endpoint. -/
theorem from_prefix {b n : ℕ} (hb : 2 ≤ b)
    (hprefix : ∀ K : ℕ, 32 ≤ K → 3000 * (K : ℝ) ≤ log (log n) →
      (K : ℝ) * n / 32 < blocks (digit b (Real.exp 1)) (K*n) n) :
    (n : ℝ) * log (log n) / 100000 < complexity b (Real.exp 1) n := by
  by_cases hs : log (log n) ≤ 100000
  · exact elementary_bound hb n hs
  let K := ⌈log (log n) / 3125⌉₊
  have lo : log (log n) / 3125 ≤ (K : ℝ) := Nat.le_ceil _
  have hi : (K : ℝ) < log (log n) / 3125 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk : (32 : ℝ) ≤ (K : ℝ) := by linarith
  have h := hprefix K (by exact_mod_cast hk) (by linarith)
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le h ?_)
  · linarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) n)]
  · exact_mod_cast blocks_le_complexity hb (Real.exp 1) (K*n) n

theorem loglog_limit : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem divergent_ratio {b : ℕ} {x : ℝ} {A : ℝ} (hA : 0 < A)
    (h : ∀ᶠ n : ℕ in atTop, (n : ℝ) * log (log n) / A < complexity b x n) :
    Tendsto (fun n : ℕ => (complexity b x n : ℝ) / n) atTop atTop := by
  refine tendsto_atTop.2 fun c => ?_
  filter_upwards [h,loglog_limit.eventually (eventually_ge_atTop (c*A)),
    eventually_gt_atTop 0] with n hn hc hp
  change c*A ≤ log (log n) at hc
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < n)]
  have ht := (div_lt_iff₀ hA).mp hn
  apply le_of_mul_le_mul_right _ hA
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) n)]

/-- The uniform consequence for the algebraic-dependence theorem. -/
theorem uniform_growth {x : ℝ} {A : ℝ} (hA : 0 < A) (s : ℕ)
    (hprefix : ∀ b n C : ℕ, 2 ≤ b → 2 ≤ n → 1 ≤ C → A * C ≤ log (log n) →
      C*n < blocks (digit b x) (15*s*C*n) n) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      (n : ℝ) * log (log n) / (2*A) < complexity b x n := by
  filter_upwards [loglog_limit.eventually (eventually_ge_atTop (2*A)),
    eventually_ge_atTop 2] with n hn h2 b hb
  change 2*A ≤ log (log n) at hn
  let C := ⌊log (log n) / A⌋₊
  have hi : log (log n) / A < (C : ℝ) + 1 := Nat.lt_floor_add_one _
  have lo : (C : ℝ) ≤ log (log n) / A := Nat.floor_le (by
    exact div_nonneg (by linarith) hA.le)
  have hl := (le_div_iff₀ hA).mp lo
  have hu := (div_lt_iff₀ hA).mp hi
  have hC : 1 ≤ C := by
    apply Nat.le_of_not_lt
    intro hc
    have hz : C = 0 := by omega
    rw [hz,Nat.cast_zero] at hu
    linarith
  have hp := lt_of_lt_of_le (hprefix b n C hb h2 hC (by linarith))
    (blocks_le_complexity hb x (15*s*C*n) n)
  have hp' : (C : ℝ)*n < complexity b x n := by exact_mod_cast hp
  apply lt_of_le_of_lt _ hp'
  rw [div_le_iff₀ (by positivity : 0 < 2*A)]
  have h' : log (log n) ≤ 2*(C:ℝ)*A := by linarith
  linarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) n)]

end EBlocks
