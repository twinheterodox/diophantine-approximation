module
public import EBlocks.ManyCaps
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι]

def axes (S : Set ι) : Submodule ℚ (ι → ℚ) :=
  span ℚ ((fun i => Pi.single i 1) '' S)

def discard (I : Submodule ℚ (ι → ℚ)) (S U : Set ι) :=
  axes S ⊓ I ⊔ axes (S ∩ U)

omit [Fintype ι] in
theorem axes_mono {S T : Set ι} (h : S ⊆ T) : axes S ≤ axes T := span_mono (Set.image_mono h)

omit [Fintype ι] in
theorem axes_zero {S : Set ι} {x : ι → ℚ} (hx : x ∈ axes S) {i : ι} (hi : i ∉ S) : x i = 0 := by
  unfold axes at hx
  induction hx using span_induction with
  | mem _ h =>
    obtain ⟨j,hj,rfl⟩ := h
    simp [show i ≠ j by rintro rfl; contradiction]
  | zero => rfl
  | add _ _ _ _ h g => simp [h,g]
  | smul _ _ _ h => simp [h]

theorem axes_full : axes (Set.univ : Set ι) = ⊤ := by
  apply top_unique
  intro x _
  have he : x = ∑ i, x i • (Pi.single i 1 : ι → ℚ) := by
    ext i; simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i,Set.mem_univ _,rfl⟩)

theorem extend_target {V X : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup X] [Module ℚ X] {Y : Type} [AddCommGroup Y] [Module ℚ Y] (A : V →ₗ[ℚ] X) (B : V →ₗ[ℚ] Y) (he : ∀ x, A x = 0 → B x = 0) :
    ∃ f : X →ₗ[ℚ] Y, ∀ x, f (A x) = B x := by
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨h,hh⟩ := A.range.subtype.exists_leftInverse_of_injective A.range.ker_subtype
  refine ⟨B.comp (g.comp h),fun x => ?_⟩
  have lh : h (A x) = A.rangeRestrict x := DFunLike.congr_fun hh (A.rangeRestrict x)
  have rh : A (g (A.rangeRestrict x)) = A x :=
    congrArg Subtype.val (DFunLike.congr_fun hg (A.rangeRestrict x))
  change B (g (h (A x))) = B x
  rw [lh,← sub_eq_zero,← map_sub]
  exact he _ (by rw [map_sub,rh,sub_self])

theorem discard_cost (I : Submodule ℚ (ι → ℚ)) {S T : Set ι} (U : Set ι) (h : S ⊆ T) :
    finrank ℚ (axes T) + finrank ℚ ((axes (S \ U)).map I.mkQ) ≤
      finrank ℚ (axes S ⊔ discard I T U : Submodule ℚ (ι → ℚ)) +
        finrank ℚ ((axes (T \ U)).map I.mkQ) := by
  let X := axes S ⊔ discard I T U
  let Y := axes T
  have hxy : X ≤ Y := sup_le (axes_mono h)
    (sup_le inf_le_left (axes_mono Set.inter_subset_left))
  have hz : (axes (S \ U)).map I.mkQ ≤ (axes (T \ U)).map I.mkQ :=
    map_mono (axes_mono (Set.sdiff_subset_sdiff_left h))
  let G := I.mkQ.comp Y.subtype
  let F := X.mkQ.comp Y.subtype
  have hker : LinearMap.ker G ≤ LinearMap.ker F := by
    intro x hx
    exact (Quotient.mk_eq_zero X).mpr (Submodule.mem_sup_right
      (Submodule.mem_sup_left (show x.val ∈ Y ⊓ I from
        ⟨x.property,(Quotient.mk_eq_zero I).mp hx⟩)))
  obtain ⟨f,hf⟩ := extend_target G F (fun _ h => hker h)
  have he (x : ι → ℚ) (hx : x ∈ Y) : f (I.mkQ x) = X.mkQ x := hf ⟨x,hx⟩
  have ha : ((axes (S \ U)).map I.mkQ).map f ≤ ⊥ := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have hv : x ∈ X := Submodule.mem_sup_left (axes_mono Set.sdiff_subset hx)
    rw [he _ (hxy hv)]
    exact (Quotient.mk_eq_zero X).mpr hv
  have hb : Y ≤ X ⊔ axes (T \ U) := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_cases hu : i ∈ U
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_sup_right
        (subset_span ⟨i,⟨hi,hu⟩,rfl⟩)))
    · exact Submodule.mem_sup_right (subset_span ⟨i,⟨hi,hu⟩,rfl⟩)
  have hd : Y.map X.mkQ ≤ ⊥ ⊔ ((axes (T \ U)).map I.mkQ).map f := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,hoa,b,hob,rfl⟩ := Submodule.mem_sup.mp (hb hx)
    rw [map_add,show X.mkQ a = 0 from (Quotient.mk_eq_zero X).mpr hoa,zero_add]
    exact Submodule.mem_sup_right ⟨_,⟨b,hob,rfl⟩,he b (axes_mono Set.sdiff_subset hob)⟩
  have hc := rank_growth f hz ha hd
  have hq := F.finrank_range_add_finrank_ker
  have heq : LinearMap.range F = Y.map X.mkQ := by simp [F,LinearMap.range_comp]
  have hke : (LinearMap.ker F).map Y.subtype ≤ X := by
    rintro _ ⟨a,ha,rfl⟩; exact (Quotient.mk_eq_zero X).mp ha
  have hk := Submodule.finrank_mono hke
  rw [finrank_map_subtype_eq] at hk
  rw [heq] at hq
  rw [finrank_bot] at hc
  change finrank ℚ Y + _ ≤ finrank ℚ X + _
  omega

end EBlocks
