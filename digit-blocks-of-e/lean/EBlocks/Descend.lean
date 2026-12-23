module
public import EBlocks.Action
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module Submodule Real Matrix
open scoped Classical
variable {ι : Type} [Fintype ι]

theorem extend_action {V X : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup X] [Module ℚ X] (A B : V →ₗ[ℚ] X) (he : ∀ x, A x = 0 → B x = 0) :
    ∃ f : X →ₗ[ℚ] X, ∀ x, f (A x) = B x := by
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨h,hh⟩ := A.range.subtype.exists_leftInverse_of_injective A.range.ker_subtype
  refine ⟨B.comp (g.comp h),fun x => ?_⟩
  have lh : h (A x) = A.rangeRestrict x := DFunLike.congr_fun hh (A.rangeRestrict x)
  have rh : A (g (A.rangeRestrict x)) = A x :=
    congrArg Subtype.val (DFunLike.congr_fun hg (A.rangeRestrict x))
  change B (g (h (A x))) = B x
  rw [lh,← sub_eq_zero,← map_sub]
  exact he _ (by rw [map_sub,rh,sub_self])

theorem descend {N : ℕ} {H T t : ℝ} (hn : 100 ≤ N) (hh : 1 ≤ H)
    (hn' : Fintype.card ι ≤ N) {v : ι → ℝ} {S : Set ι} {M : Matrix ι ι ℤ}
    (hp : relations v T H = relations v T ((N:ℝ)^64*H)) (ha : acts M v t T S) :
    ∃ f : Module.End ℚ ((ι → ℚ) ⧸ relations v T H), ∀ x : ι → ℚ, (∀ i ∈ S, x i = 0) →
      f ((relations v T H).mkQ x) =
        (relations v T H).mkQ (M.map (Int.castRingHom ℚ) *ᵥ x) := by
  let X : Submodule ℚ (ι → ℚ) :=
    { carrier := {x | ∀ i ∈ S, x i = 0}
      add_mem' := fun hx hy i hi => by simp [hx i hi,hy i hi]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun a _ hx i hi => by simp [hx i hi] }
  let q := (relations v T H).mkQ
  let m := (M.map (Int.castRingHom ℚ)).mulVecLin
  have he (x : X) (h : q.comp X.subtype x = 0) :
      (q.comp m).comp X.subtype x = 0 := by
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (action_preserves hn hh hn' hp ha ((Submodule.Quotient.mk_eq_zero _).mp h) x.property)
  obtain ⟨f,hf⟩ := extend_action _ _ he
  exact ⟨f,fun x hx => hf ⟨x,hx⟩⟩

end EBlocks
