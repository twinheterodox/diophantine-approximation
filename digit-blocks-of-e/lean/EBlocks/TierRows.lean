module
public import EBlocks.TwoPoints
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι ρ : Type} [Fintype ι] [Fintype ρ]

theorem tier_span (f : (ρ → ℚ) →ₗ[ℚ] (ι → ℚ)) (p : ι → Prop) [DecidablePred p] :
    finrank ℚ (LinearMap.range ((mask p).comp f)) =
    finrank ℚ (span ℚ ((LinearMap.toMatrix' f).row '' {i | p i})) := by
  let A := LinearMap.toMatrix' ((mask p).comp f)
  have he : A.mulVecLin = (mask p).comp f := by
    ext x i
    simp [A]
  rw [← he]
  change A.rank = _
  rw [Matrix.rank_eq_finrank_span_row]
  have ha (i : ι) : A.row i = if p i then (LinearMap.toMatrix' f).row i else 0 := by
    ext j
    by_cases h : p i <;> simp [A, Matrix.row,LinearMap.toMatrix'_apply,mask,h]
  apply congrArg (fun W : Submodule ℚ (ρ → ℚ) => finrank ℚ W)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [ha]; split
    · exact subset_span ⟨_,by assumption,rfl⟩
    · exact zero_mem _
  · apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact subset_span ⟨i,by simp [ha, show p i from hi]⟩

theorem full_rows (f : (ρ → ℚ) →ₗ[ℚ] (ι → ℚ)) (hf : Function.Injective f) :
    span ℚ (Set.range (LinearMap.toMatrix' f).row) = ⊤ := by
  apply eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_row]
  have hi : Function.Injective (LinearMap.toMatrix' f).mulVecLin := by
    intro x y h
    apply hf
    simpa only [mulVecLin_apply,LinearMap.toMatrix'_mulVec] using h
  exact LinearMap.finrank_range_of_inj hi

def selectMap (G : Matrix ι ι ℤ) (u : ρ → ι) : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ) :=
  LinearMap.pi fun i => (LinearMap.proj (u i)).comp (G.map (Int.castRingHom ℚ)).mulVecLin

theorem tier_select (G : Matrix ι ι ℤ) (hg : G.det ≠ 0) {β : ι → ℝ}
    (hw : ∀ i, ValidWeight (β i)) (S : Submodule ℚ (ι → ℚ))
    (hc : Fintype.card ρ = finrank ℚ S) :
    ∃ u : ρ → ι, Function.Bijective ((selectMap G u).comp S.subtype) ∧
      rowCost (tier G β) (fun _ => 1) S = ∑ i, (unitsOf (β (u i)):ℤ) := by
  let e : (ρ → ℚ) ≃ₗ[ℚ] S := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi,hc])
  let L := S.subtype.comp e.toLinearMap
  let f := (G.map (Int.castRingHom ℚ)).mulVecLin.comp L
  have hi : Function.Injective f := by
    have hu : IsUnit (G.map (Int.castRingHom ℚ)) := by
      rw [isUnit_iff_isUnit_det, ← (show (Int.castRingHom ℚ) G.det = (G.map (Int.castRingHom ℚ)).det from RingHom.map_det _ _), isUnit_iff_ne_zero]
      simpa using hg
    exact (mulVec_injective_of_isUnit hu).comp (S.subtype_injective.comp e.injective)
  obtain ⟨u,hu,hr⟩ := select_rows _ (fun i => unitsOf (β i)) 1655 (full_rows f hi)
  refine ⟨u,?_,?_⟩
  · let g := (selectMap G u).comp S.subtype
    have hin : Function.Injective ((LinearMap.toMatrix' (g.comp e.toLinearMap)).mulVec) :=
      mulVec_injective_of_isUnit (linearIndependent_row_iff_isUnit.mp hu)
    have hi' : Function.Injective (g.comp e.toLinearMap) := by
      intro x y h
      apply hin
      simpa only [LinearMap.toMatrix'_mulVec] using h
    have hbi := LinearMap.injective_iff_surjective.mp hi'
    exact ⟨fun x y h => by
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      exact congrArg e (hi' h),Function.Surjective.of_comp hbi⟩
  · have hL : LinearMap.range L = S := by
      rw [show L = _ from rfl,LinearMap.range_comp,LinearMap.range_eq_top.mpr e.surjective,
        Submodule.map_top,range_subtype]
    have he : ∑ i, (unitsOf (β (u i)):ℤ) =
        ∑ k : Fin 1655, ∑ i, if k.val < unitsOf (β (u i)) then (1:ℤ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => (tier_count (units_eq (hw (u i))).2.2).symm
    rw [rowCost,he]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.cast_one,one_mul,sum_boole,← hL,← LinearMap.range_comp]
    rw [show (tier G β k).comp L = (mask fun i => k.val < unitsOf (β i)).comp f from rfl,
      tier_span]
    exact_mod_cast hr (k.val+1) k.isLt

end EBlocks
