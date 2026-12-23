module
public import EBlocks.Precision
public import EBlocks.Plateau
public import Mathlib.LinearAlgebra.Basis.VectorSpace
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module Submodule

variable {K V U : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- A map onto the new classes cannot increase relative dimension. -/
theorem rank_growth (f : V →ₗ[K] U) {A B : Submodule K V} {X Y : Submodule K U}
    (hab : A ≤ B) (ha : A.map f ≤ X) (hb : Y ≤ X ⊔ B.map f) :
    finrank K Y + finrank K A ≤ finrank K X + finrank K B := by
  obtain ⟨C,hd,he⟩ := IsModularLattice.exists_disjoint_and_sup_eq hab
  rw [← he,Submodule.map_sup,← sup_assoc,sup_eq_left.mpr ha] at hb
  have h₁ := Submodule.finrank_mono hb
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq X (C.map f)
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq A C
  rw [he,hd.eq_bot,finrank_bot] at h₃
  have h₄ := Submodule.finrank_map_le f C
  omega

theorem relative_rank (f : V →ₗ[K] U) {A B : Submodule K V} (hab : A ≤ B) :
    finrank K (B.map f) + finrank K A ≤ finrank K (A.map f) + finrank K B :=
  rank_growth f hab le_rfl le_sup_right

/-- The space generated from X by the first s powers of an endomorphism. -/
def orbit (X : Submodule K V) (f : V →ₗ[K] V) : ℕ → Submodule K V
  | 0 => ⊥
  | i+1 => X ⊔ (orbit X f i).map f

variable (X : Submodule K V) (f : V →ₗ[K] V)

omit [FiniteDimensional K V] in
theorem orbit_mono : Monotone (orbit X f) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => rw [orbit]; exact bot_le
  | succ i ih =>
    rw [orbit.eq_2 X f (i+1),orbit.eq_2 X f i]
    exact sup_le_sup le_rfl (Submodule.map_mono ih)

def ranks (X : Submodule K V) (f : V →ₗ[K] V) (i : ℕ) : ℝ :=
  finrank K (orbit X f i)

theorem orbit_decreasing (W : ℕ) : DecreasingSteps (ranks X f) W := by
  intro i j hij _
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hd : (orbit X f j).map f ≤ orbit X f (j+1) := by
      rw [orbit.eq_2 X f j]; exact le_sup_right
    have he : orbit X f (j+2) ≤ orbit X f (j+1) ⊔ (orbit X f (j+1)).map f := by
      rw [orbit.eq_2 X f (j+1)]
      apply sup_le_sup _ le_rfl
      rw [orbit.eq_2 X f j]
      exact le_sup_left
    have h := rank_growth f (orbit_mono X f (Nat.le_succ j)) hd he
    apply le_trans _ (ih (by omega))
    have h₁ : ranks X f (j+2) + ranks X f j ≤ ranks X f (j+1) + ranks X f (j+1) := by
      unfold ranks; exact_mod_cast h
    linarith

theorem orbit_average {B W : ℕ} (hb : 3*B = W) (hw : 10000 ≤ W) :
    (∑ i ∈ range W, ranks X f (i+1)) ≤ 1.501*W*ranks X f B :=
  average_bound (orbit_decreasing X f W) (by rw [ranks,orbit,finrank_bot,Nat.cast_zero]) hb hw
    (by unfold ranks; positivity)

end EBlocks
