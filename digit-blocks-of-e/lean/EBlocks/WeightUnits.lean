module
public import EBlocks.DualReduction
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι]

def unitsOf (b : ℝ) : ℕ := ⌊1026+1024*b⌋₊

theorem units_eq {b : ℝ} (h : ValidWeight b) :
    (unitsOf b:ℝ) = 1026+1024*b ∧ 631 ≤ unitsOf b ∧ unitsOf b ≤ 1655 := by
  obtain ⟨hl,hu,d,hd⟩ := h
  have hp : (0:ℝ) ≤ 1026 + (d:ℝ) := by linarith
  have he : 1026+1024*b = ((1026+d:ℤ).toNat:ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (show 0 ≤ 1026+d by exact_mod_cast hp)]
    push_cast
    linarith
  have hf : (unitsOf b:ℝ) = 1026+1024*b := by rw [unitsOf,he,Nat.floor_natCast]
  exact ⟨hf,by exact_mod_cast (show 631 ≤ (unitsOf b:ℝ) by linarith),
    by exact_mod_cast (show (unitsOf b:ℝ) ≤ 1655 by linarith)⟩

theorem units_sum {β : ι → ℝ} (hp : 0 < Fintype.card ι) (hw : ∀ i, ValidWeight (β i))
    (hm : (∑ i, β i) ≤ -(Fintype.card ι:ℝ)/160) :
    ∑ i, (unitsOf (β i):ℤ) < 1024*(Fintype.card ι:ℤ) := by
  have hu : (∑ i, (unitsOf (β i):ℝ)) < 1024*(Fintype.card ι:ℝ) := by
    simp_rw [fun i => (units_eq (hw i)).1]
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum]
    linarith [show 0 < (Fintype.card ι:ℝ) by exact_mod_cast hp]
  exact_mod_cast hu

end EBlocks
