module
public import EBlocks.Available
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Matrix Module Submodule Real
open scoped Classical

variable {ι V m : Type} [Fintype ι] [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [Fintype m]

theorem coordinate_span (v : ι → ℝ) (T H : ℝ) :
    span ℚ (Set.range (coordinate v T H)) = ⊤ := by
  let I := relations v T H
  have he : Set.range (coordinate v T H) =
      I.mkQ '' Set.range (fun i => Pi.single i (1:ℚ)) := by
    rw [← Set.range_comp]; rfl
  rw [he,← Submodule.map_span]
  have ht : span ℚ (Set.range (fun i : ι => Pi.single i (1:ℚ))) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact (mem_span_range_iff_exists_fun ℚ).mpr ⟨x,by ext i; simp [Finset.sum_apply,Pi.single_apply]⟩
  rw [ht,Submodule.map_top,Submodule.range_mkQ]

theorem quotient_coords (D : Submodule ℚ V) :
    ∃ q : V →ₗ[ℚ] (Fin (finrank ℚ (V ⧸ D)) → ℚ), Function.Surjective q ∧ LinearMap.ker q = D := by
  let e := (Module.finBasis ℚ (V ⧸ D)).equivFun
  refine ⟨e.toLinearMap.comp D.mkQ,e.surjective.comp D.mkQ_surjective,?_⟩
  ext x
  change e (D.mkQ x) = 0 ↔ x ∈ D
  rw [map_eq_zero_iff e e.injective,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]

variable {α γ : Type} [Fintype α] [Fintype γ] {W j k : ℕ}

def high (a : Labels α γ W j k → V) (s : ℕ) :=
  span ℚ (a '' {u | s ≤ u.1.val})

def leading (a : Labels α γ W j k → V) (s : ℕ) (q : V →ₗ[ℚ] (m → ℚ)) :
    Matrix m (reduced α γ W j k s) ℚ :=
  Matrix.of fun i u => q (a u) i

theorem high_cost (a : Labels α γ W j k → V) (s : ℕ) (q : V →ₗ[ℚ] (m → ℚ))
    (ha : span ℚ (Set.range a) = ⊤) (hq : Function.Surjective q) (hk : high a s ≤ LinearMap.ker q) :
    Fintype.card m + finrank ℚ (space a (reduced α γ W j k s)) ≤
      (leading a s q).rank + finrank ℚ (level a s) := by
  have hg : level a s ⊔ high a s = ⊤ := by
    rw [level,high,← span_union,← Set.image_union]
    have hu : {u : Labels α γ W j k | u.1.val < s} ∪ {u | s ≤ u.1.val} = Set.univ := by
      ext u; simp [lt_or_ge]
    rw [hu,Set.image_univ,ha]
  have hz : (high a s).map q = ⊥ := by
    apply eq_bot_iff.mpr
    rw [map_le_iff_le_comap,comap_bot]
    exact hk
  have ht : (level a s).map q = ⊤ := by
    have he := congrArg (Submodule.map q) hg
    rwa [Submodule.map_sup,hz,sup_bot_eq,Submodule.map_top,LinearMap.range_eq_top.mpr hq] at he
  have hsub : space a (reduced α γ W j k s) ≤ level a s := by
    apply span_mono
    apply Set.image_mono
    intro u hu
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hu).1).1).2
  have hJ : (leading a s q).rank =
      finrank ℚ ((space a (reduced α γ W j k s)).map q) := by
    rw [Matrix.rank_eq_finrank_span_cols,space,Submodule.map_span,Set.image_image,Set.image_eq_range]
    rfl
  have h := relative_rank q hsub
  rw [ht,finrank_top,finrank_pi,← hJ] at h
  exact h

end EBlocks
