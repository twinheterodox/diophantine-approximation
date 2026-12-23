module
public import EBlocks.Many
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ] {U m : ℕ} {B T : ℝ}
  {G : Matrix ι ι ℤ} {a : ι → ℕ} {β : ι → ℝ} {S : Submodule ℚ (ι → ℚ)}

omit [Fintype κ] in
theorem short_exists {f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)} {H : ℝ}
    (h : 0 < finrank ℚ (shortSpace f H)) :
    ∃ c : ι → ℤ, c ≠ 0 ∧ (fun i => (c i:ℚ)) ∈ shortSpace f H ∧
      ∀ i, |(c i:ℝ)| ≤ exp H := by
  by_contra! hn
  have he : shortSpace f H ≤ ⊥ := by
    apply span_le.mpr
    rintro _ ⟨c,hc,hf,rfl⟩
    by_cases hz : c = 0
    · simp [hz]; rfl
    · obtain ⟨i,hi⟩ := hn c hz (subset_span ⟨c,hc,hf,rfl⟩)
      exact (hi.not_ge (hc i)).elim
  rw [le_bot_iff.mp he,finrank_bot] at h
  omega

theorem small_nonempty (h : PadeData G a β B T) (hs : Best G a β S) (hm : 0 < m) :
    0 < finrank ℚ (smallKernel G a β m B) := by
  have hi := many_solutions h hs m
  have he := Int.mul_le_mul_of_nonneg_left (show 1 ≤ gain G β S from hs.2.1) (Int.natCast_nonneg m)
  rw [mul_one] at he
  omega

theorem initial_cost (hu : 513 ≤ U) (hb : 1 ≤ B) :
    heightLimit U (64*U^2) B ≤ (U:ℝ)^20*B := by
  have h : (513:ℝ) ≤ U := by exact_mod_cast hu
  have hp : (1:ℝ) ≤ U := by linarith
  have h₁ : 131073 ≤ (U:ℝ)^8 := by
    have := pow_le_pow_left₀ (show (0:ℝ) ≤ 513 by norm_num) h 8
    linarith
  have h₂ : (U:ℝ)^9 ≤ (U:ℝ)^12 := pow_le_pow_right₀ hp (by decide)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (U:ℝ)^12*B by positivity)
  unfold heightLimit orderAt
  push_cast
  linarith [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ B by linarith),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ (U:ℝ)^12 by positivity)]

end EBlocks
