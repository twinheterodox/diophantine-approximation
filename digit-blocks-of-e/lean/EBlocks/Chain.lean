module
public import EBlocks.TilesGeneral
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {α γ : Type} [Fintype α] [Fintype γ] {W j k s l : ℕ}

def layer (α γ : Type) [Fintype α] [Fintype γ] (W j k s n : ℕ) : Set (Labels α γ W j k) :=
  {u | mass u.2.1 + s ≤ j+n ∧ mass u.2.2 + s ≤ k+n}

def upper (α γ : Type) [Fintype α] [Fintype γ] (W j k l : ℕ) : Set (Labels α γ W j k) :=
  {u | l ≤ u.1.val}

theorem layer_last : layer α γ W j k s s = Set.univ := by
  ext i
  simp [layer,show mass i.2.1 ≤ j from i.2.1.property,show mass i.2.2 ≤ k from i.2.2.property]

theorem layer_mono : Monotone (layer α γ W j k s) := by
  intro a c h i hi
  exact ⟨hi.1.trans (by omega),hi.2.trans (by omega)⟩

theorem layer_rank (v : Labels α γ W j k → ℝ) (T H : ℝ) (hj : s ≤ j) (hk : s ≤ k) (l : ℕ) :
    let I := relations v T H
    let U := upper α γ W j k l
    let a := coordinate v T H
    ((axes (layer α γ W j k s 0 \ U)).map I.mkQ = space a (capped α γ W j k l s)) ∧
      (axes (layer α γ W j k s s \ U)).map I.mkQ = level a l := by
  let U := upper α γ W j k l
  have he : layer α γ W j k s 0 \ U = ↑(capped α γ W j k l s) := by
    ext i
    simp [layer,U,upper,capped,rowsAt]
    omega
  have hf : layer α γ W j k s s \ U = {u | u.1.val < l} := by
    ext i; simp [layer_last,U,upper]
  dsimp only
  rw [he,hf,axes,axes,map_span,map_span,Set.image_image,Set.image_image]
  exact ⟨rfl,rfl⟩

variable {ξ : ℝ} {b r : ℕ} {S : Finset ℕ} {w : ℕ → ℕ}

theorem tile_move (u i : Indices ξ b r W j k S w)
    (h : multiplier ξ b r W j k S w i u ≠ 0) :
    u.1.val ≤ i.1.val ∧ mass i.2.1 ≤ mass u.2.1 + 1 ∧ mass i.2.2 ≤ mass u.2.2 + 1 := by
  have he : ∃ l ∈ S, tile u l = some i := by
    by_contra! hc
    exact h (sum_eq_zero fun l hl => ite_eq_right (hc l hl))
  obtain ⟨l,hl,he⟩ := he
  rw [tile,dite_eq_left hl] at he
  split at he
  · cases Option.some.inj he
    refine ⟨Nat.le_add_right _ _,?_,?_⟩
    · by_cases hy : mass u.2.1 < j
      · exact (raised _ _ hy).2.le
      · exact le_trans (show mass (raisePower _ u.2.1) ≤ j from (raisePower _ u.2.1).property)
          (by omega)
    · by_cases hx : mass u.2.2 < k
      · exact (raised _ _ hx).2.le
      · exact le_trans (show mass (raisePower _ u.2.2) ≤ k from (raisePower _ u.2.2).property)
          (by omega)
  · contradiction

end EBlocks
