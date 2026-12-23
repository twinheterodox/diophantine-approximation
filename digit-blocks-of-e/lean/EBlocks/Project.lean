module
public import EBlocks.Freedom
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem detection (S : Submodule ℚ (ι → ℚ)) :
    ∃ r : Fin (finrank ℚ S) → ι, ∀ x ∈ S, (∀ j, x (r j) = 0) → x = 0 := by
  let b := Module.finBasis ℚ S
  let a := S.subtype ∘ b
  have hi := b.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  obtain ⟨r,hr⟩ := pivot_rows _ hi
  refine ⟨r,?_⟩
  intro x hx hz
  let c := fun i => b.repr ⟨x,hx⟩ i
  have he : ∑ i, c i • a i = x := by
    simpa only [a,c,Function.comp_apply,map_sum,map_smul,Submodule.subtype_apply] using congrArg S.subtype (b.sum_repr ⟨x,hx⟩)
  have hc : c = 0 := by
    let : DecidableEq (Fin (finrank ℚ S)) := fun i j => Classical.propDecidable (i = j)
    apply Matrix.eq_zero_of_mulVec_eq_zero hr
    ext j
    have hj := congrFun he (r j)
    rw [hz j] at hj
    simpa [a,mulVec,dotProduct,Finset.sum_apply,mul_comm] using hj
  simpa [hc] using he.symm

def shortSpace (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) (H : ℝ) :=
  span ℚ {x | ∃ c : ι → ℤ, (∀ i, |(c i:ℝ)| ≤ exp H) ∧
    f (fun i => (c i:ℚ)) = 0 ∧ x = fun i => (c i:ℚ)}

omit [Fintype ι] [Fintype κ] in
theorem short_kernel (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) (H : ℝ) :
    shortSpace f H ≤ f.ker := by
  apply span_le.mpr
  rintro _ ⟨_,_,he,rfl⟩
  exact LinearMap.mem_ker.mpr he

end EBlocks
