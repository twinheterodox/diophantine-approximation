module
public import EBlocks.Endpoints
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι ρ : Type} [Fintype ρ] {M : ℕ}
  {S T : Submodule ℚ (ι → ℚ)} {H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)}

theorem covers (hh : Function.Bijective (H.comp S.subtype)) (v : ρ → ι → ℚ)
    (hs : ∀ j, v j ∈ S) (ht : ∀ j, v j ∈ T)
    (hv : (Matrix.of fun i j => H (v j) i).det ≠ 0) : S ≤ T := by
  let A := Matrix.of fun i j => H (v j) i
  have ha : Function.Injective A.mulVecLin :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hv))
  intro x hx
  obtain ⟨c,hc⟩ := LinearMap.injective_iff_surjective.mp ha (H x)
  have he : ∑ i, c i • v i = x := by
    have hsum : ∑ i, c i • v i ∈ S := Submodule.sum_mem _ fun i _ => S.smul_mem _ (hs i)
    apply congrArg Subtype.val (hh.1 (a₁ := ⟨_,hsum⟩) (a₂ := ⟨x,hx⟩) ?_)
    change H (∑ i, c i • v i) = H x
    rw [← hc]
    ext j
    simp [A,mulVec,dotProduct,Finset.sum_apply,mul_comm]
  rw [← he]
  exact Submodule.sum_mem _ fun i _ => T.smul_mem _ (ht i)

def BasisBound (a : ι → ℕ) (V : Submodule ℚ (Fin M × ι → ℚ))
    (H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)) [Fintype ι] : Prop :=
  ∃ (x : ρ → Fin M × ι → ℚ) (d : ρ → ℕ),
    (∀ j, x j ∈ V) ∧ (∀ j, d j < Fintype.card ι) ∧
    let W := wronskian (fun j n => polyCol H ((stepQ M a ^ n) (x j))) d
    W ≠ 0 ∧ W.natDegree + finrank ℚ V ≤ M * Fintype.card ρ

theorem wronskian_at_one (H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)) (a : ι → ℕ)
    (x : ρ → Fin M × ι → ℚ) (b : ρ → ℕ) :
    eval 1 (wronskian (fun j n => polyCol H ((stepQ M a ^ n) (x j))) b) =
      (Matrix.of fun i j => H (atPoint M 1 ((stepQ M a ^ b j) (x j))) i).det := by
  rw [wronskian,← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  exact poly_at _ _ _ _

end EBlocks
