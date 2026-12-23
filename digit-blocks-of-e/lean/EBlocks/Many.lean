module
public import EBlocks.JetCost
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {U m : ℕ} {B T : ℝ}
  {G : Matrix ι ι ℤ} {a : ι → ℕ} {β : ι → ℝ} {S : Submodule ℚ (ι → ℚ)}

def heightLimit (U m : ℕ) (B : ℝ) := (U:ℝ)^9*(B+orderAt U m)

def smallKernel (G : Matrix ι ι ℤ) (a : ι → ℕ) (β : ι → ℝ) (m : ℕ) (B : ℝ) :=
  shortSpace (vanishMap G a β m (orderAt (Fintype.card ι) m)) (heightLimit (Fintype.card ι) m B)

theorem loss_bound {d : ℝ} (hu : 513 ≤ U) (hb : 1 ≤ B)
    (h : d * heightLimit U m B ≤ 2*(orderAt U m:ℝ)*U * (2*(U:ℝ)^2*(B+orderAt U m))) :
    16*d ≤ m := by
  have hu' : (513:ℝ) ≤ U := by exact_mod_cast hu
  have hb' : 0 < B := by linarith
  have hu'' : (131072:ℝ) ≤ (U:ℝ)^5 := by
    have : (513:ℝ)^5 ≤ (U:ℝ)^5 := pow_le_pow_left₀ (by norm_num) hu' _
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < heightLimit U m B by unfold heightLimit; positivity)
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 16)).trans
  have hi := mul_le_mul_of_nonneg_right hu''
    (show 0 ≤ (m:ℝ)*(U:ℝ)^4*(B+orderAt U m) by positivity)
  unfold heightLimit orderAt at *
  push_cast at *
  linarith only [hi]

theorem many_solutions (h : PadeData G a β B T) (hs : Best G a β S) (m : ℕ) :
    16*((m:ℤ)*gain G β S - finrank ℚ (smallKernel G a β m B)) ≤ m := by
  let U := Fintype.card ι
  let M := orderAt U m
  have hu : 513 ≤ U := h.1
  have hb := h.2.1
  have he : 2 ≤ 2*(U:ℝ)^2*(B+M) := by
    have : 1 ≤ (U:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ U))
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hd := short_dimension (vanishMap G a β m M) (H := heightLimit U m B) he
    (cube_equations h m _)
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← mul_assoc (2:ℝ) (M:ℝ)] at hd
  have hl : 16*((finrank ℚ (padeSpace G a β m):ℤ) - finrank ℚ (smallKernel G a β m B)) ≤ m := by
    have hreal := loss_bound (m := m) hu hb hd
    unfold padeSpace smallKernel
    exact_mod_cast hreal
  have hr := pade_lower G h.2.2.2.2.2.2.1 m hs.1
  linarith

end EBlocks
