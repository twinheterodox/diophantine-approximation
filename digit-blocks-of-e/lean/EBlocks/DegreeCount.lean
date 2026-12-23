module
public import EBlocks.Filtration
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] {M : ℕ}
  {V : Submodule ℚ (Fin M × ι → ℚ)} {H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)} {a : ι → ℕ}

omit [Fintype ρ] in
theorem lead_count (hh : Function.Bijective (H.comp (splitHull a V).subtype)) (q : Fin M) :
    finrank ℚ (LinearMap.range (leadMap V H q)) + finrank ℚ (below V q.val) =
      finrank ℚ (below V (q.val+1)) := by
  have he : (LinearMap.ker (leadMap V H q)).map (below V (q.val+1)).subtype = below V q.val := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨hv,ht⟩ := x.property
      refine ⟨hv,fun r hr => ?_⟩
      rcases eq_or_lt_of_le hr with hr|hr
      · have hr' : r = q := Fin.ext hr.symm
        subst r
        have hz : (q.val.factorial:ℚ)⁻¹ • H (rowAt x.val q) = 0 := hx
        have h0 := (smul_eq_zero.mp hz).resolve_left (by positivity)
        have hm : rowAt x.val q ∈ splitHull a V := hull_contains hv a q
        have h1 : (⟨_,hm⟩ : splitHull a V) = 0 := hh.1 (h0.trans (map_zero _).symm)
        exact congrArg Subtype.val h1
      · exact ht _ hr
    · rintro x ⟨hx,ht⟩
      have hx' : x ∈ below V (q.val+1) := ⟨hx,fun r hr => ht r (by omega)⟩
      refine ⟨⟨x,hx'⟩,?_,rfl⟩
      change (q.val.factorial:ℚ)⁻¹ • H (rowAt x q) = 0
      rw [ht _ le_rfl,map_zero,smul_zero]
  rw [← he,finrank_map_subtype_eq,LinearMap.finrank_range_add_finrank_ker]

omit [Fintype ρ] in
theorem lead_sum (hh : Function.Bijective (H.comp (splitHull a V).subtype)) :
    ∑ q : Fin M, finrank ℚ (LinearMap.range (leadMap V H q)) = finrank ℚ V := by
  have h0 : below V 0 = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨_,h⟩
    exact (show x = 0 from funext fun p => congrFun (h p.1 (Nat.zero_le _)) p.2)
  have hm : below V M = V :=
    le_antisymm (fun _ h => h.1) (fun _ h => ⟨h,fun q hq => by omega⟩)
  suffices ∑ q : Fin M, (finrank ℚ (LinearMap.range (leadMap V H q)):ℤ) = finrank ℚ V by
    exact_mod_cast this
  let f (n : ℕ) := (finrank ℚ (below V n):ℤ)
  calc
    _ = ∑ q : Fin M, (f (q.val+1) - f q.val) := by
      apply sum_congr rfl
      intro q _
      dsimp [f]
      have := lead_count hh q
      omega
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i),sum_range_sub]
      dsimp only [f]
      rw [hm,h0,finrank_bot,Nat.cast_zero,sub_zero]

omit [Fintype ι] in
theorem lead_le (V : Submodule ℚ (Fin M × ι → ℚ)) (q : Fin M)
    {W : Submodule Fr (ρ → Fr)}
    (hw : ∀ x ∈ below V (q.val+1), extendP ρ (polyCol H x) ∈ W) :
    finrank ℚ (LinearMap.range (leadMap V H q)) ≤ finrank Fr W := by
  have he : LinearMap.range (leadMap V H q) = span ℚ (Set.range ⇑(leadMap V H q)) :=
    (span_eq (LinearMap.range (leadMap V H q))).symm
  rw [he,leading_eq]
  exact lead_rank (fun x : below V (q.val+1) => polyCol H x.val) q.val
    (fun x => poly_degree _ x.property.2) (fun x => hw _ x.property)

end EBlocks
