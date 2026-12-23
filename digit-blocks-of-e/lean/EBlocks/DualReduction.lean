module
public import EBlocks.DualSpace
public import EBlocks.Reduction
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι]

def PadeData (G : Matrix ι ι ℤ) (a : ι → ℕ) (β : ι → ℝ) (B T : ℝ) : Prop :=
  let U := Fintype.card ι
  513 ≤ U ∧ 1 ≤ B ∧ B*exp ((U:ℝ)^16) ≤ T ∧ G.det ≠ 0 ∧
    (∀ i j, |(G i j:ℝ)| ≤ exp ((U:ℝ)^2*B)) ∧ (∀ i, a i < U) ∧
    (∀ i, ValidWeight (β i)) ∧ (∑ i, β i) ≤ -(U:ℝ)/160

def BadPade : Prop :=
  ∃ (k m : ℕ) (G : Matrix (Fin k × Fin m) (Fin k × Fin m) ℤ) (β : Fin k × Fin m → ℝ)
    (B T : ℝ), PadeData G (fun i => i.1.val) β B T ∧
    ¬ PadeConclusion G (fun i => i.1.val) β B T

def dualMatrix (C : Matrix ι ι ℤ) := C.adjugateᵀ

theorem dual_nonsing (C : Matrix ι ι ℤ) (h : C.det ≠ 0) : (dualMatrix C).det ≠ 0 := by
  rw [dualMatrix,det_transpose,det_adjugate]
  exact pow_ne_zero _ h

theorem dual_reduction (h : BadBox) : BadPade := by
  obtain ⟨m,D,B,T,F,b,z,hm,hD,hb,hd,hc,hw,hmean,ht,hz,he,hs⟩ := h
  let J := 512*D
  let ι := Fin (J+D) × Fin m
  have heq : (Fintype.card ι:ℝ) = 513*(D:ℝ)*m := by
    simp only [ι,J,Fintype.card_prod,Fintype.card_fin]
    push_cast
    ring
  have hu' : J+D ≤ Fintype.card ι := by
    simp only [ι,Fintype.card_prod,Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ hm
  have hu : 513 ≤ Fintype.card ι := by unfold J at hu'; omega
  change B * exp ((513 * (D:ℝ) * m)^16) ≤ T at ht
  rw [← heq] at ht
  rw [Subsingleton.elim (instDecidableEqFin m)
    (show DecidableEq (Fin m) from fun x y => Classical.propDecidable (x = y))] at hd
  obtain ⟨τ,hτ,hdet⟩ := complete_rows _ (lift_independent J F hd hc)
  let C := fillRows (lifted J D F) τ
  let G := dualMatrix C
  let β := liftWeight b τ
  let a := fun i : ι => i.1.val
  refine ⟨J+D,m,G,β,B,T,⟨hu,hb,ht,?_,?_,fun i => i.1.isLt.trans_le hu',
    valid_lift hw τ,weight_mean (by simpa using hmean) hτ rfl⟩,?_⟩
  · exact dual_nonsing C hdet
  · exact dual_size C (le_trans (by decide : 100 ≤ 513) hu) hb (fill_size (lift_size F hc) (by linarith) τ)
  · intro hp
    have horth := dual_orthogonal (B := B) (T := T) C a β (fun i => z i.2)
    obtain ⟨c,hc',hrel,hb'⟩ := single_block G β z hp
      (fun y => horth y (by exact_mod_cast hu) hb ht hdet (lifted_error F hc b z hz he τ))
    rw [heq] at hb'
    exact hc' (hs c hb' hrel)

end EBlocks
