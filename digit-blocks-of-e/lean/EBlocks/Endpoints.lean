module
public import EBlocks.PolyPoints
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι ρ : Type} [Fintype ι] {m : ℕ} {B : ℝ}
  {G : Matrix ι ι ℤ} {a : ι → ℕ} {β : ι → ℝ}

theorem vanishes_at_zero {x : Fin (orderAt (Fintype.card ι) m) × ι → ℚ}
    (hx : x ∈ smallKernel G a β m B) (u : ρ → ι) (i : ρ) (d : ℕ)
    (hd : d < vanishing (Fintype.card ι) m (β (u i))) :
    eval 0 (polyCol (selectMap G u) ((stepQ _ a ^ d) x) i) = 0 := by
  rw [poly_at]
  unfold smallKernel shortSpace at hx
  induction hx using span_induction with
  | mem x h =>
    obtain ⟨z,hz,he,rfl⟩ := h
    have hzz : Allowed G a β m B z := ⟨hz,he⟩
    rw [iter_cast,at_zero a]
    change ((G.map (Int.castRingHom ℚ)).mulVecLin (jet _ a 0 _)) (u i) = _
    rw [← cast_eqZ,iter_eq,zero_add,eq_zero hzz _ _ hd,Int.cast_zero]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,Pi.add_apply,hx,hy,add_zero]
  | smul c x _ hx => simp only [map_smul,Pi.smul_apply,hx,smul_zero]

theorem at_one_mem {x : Fin (orderAt (Fintype.card ι) m) × ι → ℚ}
    (hx : x ∈ smallKernel G a β m B) {t : ℤ} (d : ℕ) (hd : (d:ℤ) ≤ t) :
    atPoint _ 1 ((stepQ _ a ^ d) x) ∈ evalSpan G a β m B t := by
  unfold smallKernel shortSpace at hx
  induction hx using span_induction with
  | mem x h =>
    obtain ⟨z,hz,he,rfl⟩ := h
    have hzz : Allowed G a β m B z := ⟨hz,he⟩
    rw [iter_cast]
    apply (Submodule.smul_mem_iff _
      (by positivity : ((orderAt (Fintype.card ι) m).factorial:ℚ) ≠ 0)).mp
    rw [at_one]
    exact subset_span ⟨z,hzz,d,hd,rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ hx

end EBlocks
