module
public import EBlocks.Recover
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι ρ : Type} {M : ℕ}

theorem shifted_in {a : ι → ℕ} {H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)}
    {W : Submodule Fr (ρ → Fr)} {x : Fin M × ι → ℚ}
    (hx : ∀ n : ℕ, extendP ρ (polyCol H ((stepQ M a ^ n) x)) ∈ W) (l : ℕ) (n : ℕ) :
    extendP ρ (polyCol H ((stepQ M a ^ n) (shifted a l x))) ∈ W := by
  have he (y z : Fin M × ι → ℚ) :
      extendP ρ (polyCol H (y + (l:ℚ) • z)) =
      extendP ρ (polyCol H y) + (algebraMap ℚ Fr l) • extendP ρ (polyCol H z) := by
    have hr (q : Fin M) : rowAt (y + (l:ℚ) • z) q = rowAt y q + (l:ℚ) • rowAt z q := rfl
    simp only [expand_col,hr,map_add,smul_add,sum_add_distrib]
    congr 1
    rw [smul_sum]
    refine sum_congr rfl fun i _ => ?_
    funext j
    rw [map_smul H]
    simp only [Pi.smul_apply,constQ,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,map_mul]
    ring
  rw [shifted,map_add,map_smul,← mul_apply_eq_comp,← pow_succ,he]
  exact add_mem (hx _) (W.smul_mem _ (hx _))

theorem enough_constants [Fintype ρ] {S : Submodule ℚ (ι → ℚ)}
    {H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)} (hh : Function.Bijective (H.comp S.subtype))
    {W : Submodule Fr (ρ → Fr)} (hw : S ≤ rationalPart H W) : W = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  have he : y = ∑ i : ρ, y i • constQ ρ (Pi.single i 1) := by
    ext j
    rw [Finset.sum_apply,sum_eq_single j]
    · simp [constQ]
    · intro i _ hi; simp [constQ,Pi.single_apply, Ne.symm hi]
    · simp
  rw [he]
  refine Submodule.sum_mem _ fun i _ => W.smul_mem _ ?_
  obtain ⟨x,hx⟩ := hh.2 (Pi.single i 1)
  rw [← hx]
  exact hw x.property

theorem all_iterates [Fintype ι] [Fintype ρ] {a : ι → ℕ} {V : Submodule ℚ (Fin M × ι → ℚ)}
    {H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)} (hh : Function.Bijective (H.comp (splitHull a V).subtype))
    {W : Submodule Fr (ρ → Fr)}
    (hw : ∀ x ∈ V, ∀ n : ℕ, extendP ρ (polyCol H ((stepQ M a ^ n) x)) ∈ W) :
    W = ⊤ := by
  apply enough_constants hh
  apply span_le.mpr
  rintro _ ⟨x,hx,q,k,rfl⟩
  let Y := fun x => ∀ n : ℕ, extendP ρ (polyCol H ((stepQ M a ^ n) x)) ∈ W
  have hy : ∀ y, Y y → ∀ l, Y (shifted a l y) := fun _ h l => shifted_in h l
  exact isolate a k Y hy (fun _ h hp => recover_pure a k Y hy (fun _ h => h 0) h hp) (hw x hx) q

end EBlocks
