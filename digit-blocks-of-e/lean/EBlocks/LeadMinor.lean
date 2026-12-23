module
public import EBlocks.FiniteOrder
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem coeff_det (A : Matrix κ κ ℚ[X]) (d : ℕ)
    (hd : ∀ i j, (A i j).natDegree ≤ d) :
    A.det.coeff (Fintype.card κ * d) = (A.map (fun p => p.coeff d)).det := by
  rw [det_apply',finsetSum_coeff,det_apply']
  apply sum_congr rfl
  intro σ _
  rw [← map_intCast (C : ℚ →+* ℚ[X]),coeff_C_mul,
    ← card_univ (α := κ),coeff_prod_of_natDegree_le _ _ _ (fun i _ => hd _ _)]
  rfl

theorem extend_det (A : Matrix κ κ ℚ[X]) :
    LinearIndependent Fr (fun i => extendP κ (A.col i)) ↔ A.det ≠ 0 := by
  let f := algebraMap ℚ[X] Fr
  change LinearIndependent Fr (f.mapMatrix A).col ↔ _
  rw [linearIndependent_col_iff_isUnit,isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← RingHom.map_det]
  exact (not_congr (map_eq_zero_iff f (IsFractionRing.injective _ _)))

theorem lead_independent (v : κ → ρ → ℚ[X]) (d : ℕ) (hd : ∀ j i, (v j i).natDegree ≤ d)
    (hi : LinearIndependent ℚ (fun j i => (v j i).coeff d)) :
    LinearIndependent Fr (fun j => extendP ρ (v j)) := by
  obtain ⟨u,hu⟩ := pivot_rows _ hi
  let A := Matrix.of fun i j => v j (u i)
  have hn : A.det ≠ 0 := by
    intro h
    apply hu
    change (A.map (fun p => p.coeff d)).det = _
    rw [← coeff_det A d (fun i j => hd j (u i)),h,coeff_zero]
  let L : (ρ → Fr) →ₗ[Fr] (κ → Fr) := LinearMap.pi fun i => LinearMap.proj (u i)
  exact LinearIndependent.of_comp L ((extend_det A).mpr hn)

theorem lead_rank {α : Type} (v : α → ρ → ℚ[X]) (d : ℕ)
    (hd : ∀ j i, (v j i).natDegree ≤ d) {W : Submodule Fr (ρ → Fr)}
    (hw : ∀ j, extendP ρ (v j) ∈ W) :
    finrank ℚ (span ℚ (Set.range (fun j i => (v j i).coeff d))) ≤ finrank Fr W := by
  obtain ⟨s,hs,he⟩ := basis_indices (fun j i => (v j i).coeff d)
  let : Finite s := hs.finite_of_isNoetherian
  let : Fintype s := Fintype.ofFinite _
  have hu := lead_independent (fun j : s => v j.val) d (fun _ => hd _) hs
  have hsub : span Fr (Set.range (fun j : s => extendP ρ (v j.val))) ≤ W := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hw _
  rw [← he,← Set.finrank,← linearIndependent_iff_card_eq_finrank_span.mp hs]
  apply le_trans _ (Submodule.finrank_mono hsub)
  exact (linearIndependent_iff_card_eq_finrank_span.mp hu).le

end EBlocks
