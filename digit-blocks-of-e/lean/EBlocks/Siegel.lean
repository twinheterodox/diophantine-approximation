module
public import EBlocks.Cube
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ] {E H : ℝ}

theorem count_logs {K n p v : ℕ} (he : 2 ≤ E) (hk : 1 ≤ K)
    (hc : K ^ n ≤ (2 * (⌊exp E * K⌋₊) + 1)^p * K^v) :
    ((n:ℝ) - p - v) * log K ≤ 2*(p:ℝ)*E := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hk0 : (0:ℝ) < K := by linarith
  let z := 2 * (⌊exp E * K⌋₊) + 1
  have hz : (0:ℝ) < z := by unfold z; positivity
  have hb : (z:ℝ) ≤ exp (2*E) * K := by
    have hi : 3 ≤ exp E := by linarith [add_one_le_exp E]
    have hf := Nat.floor_le (show 0 ≤ exp E * K by positivity)
    unfold z
    push_cast
    rw [two_mul E,exp_add,mul_assoc]
    have hm : 1 ≤ exp E * K := one_le_mul_of_one_le_of_one_le (by linarith) hk'
    linarith [mul_le_mul_of_nonneg_right hi (show 0 ≤ exp E * K by positivity)]
  have hlog := Real.log_le_log hz hb
  rw [Real.log_mul (exp_pos _).ne' hk0.ne',Real.log_exp] at hlog
  have hr : (K:ℝ)^n ≤ (z:ℝ)^p*(K:ℝ)^v := by exact_mod_cast hc
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at hl
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) p)]

theorem short_dimension (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) (he : 2 ≤ E)
    (ho : ∀ (x : ι → Fin ⌈exp H⌉₊) j, ∃ y : ℤ,
      |(y:ℝ)| ≤ exp E * ⌈exp H⌉₊ ∧ (y:ℚ) = f (cube x) j) :
    ((finrank ℚ f.ker:ℝ) - finrank ℚ (shortSpace f H)) * H ≤ 2*(Fintype.card ι:ℝ)*E := by
  let K := ⌈exp H⌉₊
  let Z := ⌊exp E*K⌋₊
  have hk : 1 ≤ K := Nat.ceil_pos.mpr (exp_pos H)
  have hout (x : ι → Fin K) (j : κ) :
      ∃ y : ℤ, -(Z:ℤ) ≤ y ∧ y ≤ (Z:ℤ) ∧ (y:ℚ) = f (cube x) j := by
    obtain ⟨y,hy,hf⟩ := ho x j
    have hi : y.natAbs ≤ Z := Nat.le_floor (by simpa [K] using hy)
    exact ⟨y,by omega,by omega,hf⟩
  have hc := count_cube f (Int.natCast_nonneg Z) (sub_le_iff_le_add.mpr
    (Nat.ceil_lt_add_one (exp_pos H).le).le) hout
  rw [Int.toNat_natCast] at hc
  have hl := count_logs he hk hc
  have hr := f.finrank_range_add_finrank_ker
  rw [finrank_pi] at hr
  have hr' : (finrank ℚ f.range:ℝ) + finrank ℚ f.ker = Fintype.card ι := by exact_mod_cast hr
  have hs : (finrank ℚ (shortSpace f H):ℝ) ≤ finrank ℚ f.ker := by
    exact_mod_cast Submodule.finrank_mono (short_kernel f H)
  have hn : H ≤ log K := (Real.le_log_iff_exp_le (by positivity)).mpr (Nat.le_ceil _)
  have he' : (Fintype.card ι:ℝ) - finrank ℚ f.range = finrank ℚ f.ker := by linarith
  rw [he'] at hl
  apply (mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hs)).trans
  apply hl.trans
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℚ f.ker)])
    (by linarith)

end EBlocks
