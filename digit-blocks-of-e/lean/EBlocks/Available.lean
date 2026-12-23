module
public import EBlocks.Profile
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Matrix Module Submodule
open scoped Classical

variable {m n R : Type} [Fintype m] [Fintype n] [Fintype R]
  {K E : Type} [Field K] [Field E] [Algebra K E]

omit [Algebra K E] in
theorem scalar_rank (J : Matrix m n K) (f : K →+* E) : J.rank ≤ (J.map f).rank := by
  obtain ⟨s,hi,hs⟩ := basis_indices J.col
  have hcard : Fintype.card s = J.rank := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs,
      Matrix.rank_eq_finrank_span_cols]
  obtain ⟨r,hr⟩ := pivot_rows _ hi
  let : DecidableEq s := fun a b => Classical.propDecidable (a = b)
  let D := J.submatrix r (Subtype.val : s → n)
  have hdet : (f.mapMatrix D).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact map_ne_zero_of_mem_nonZeroDivisors _ f.injective (mem_nonZeroDivisors_of_ne_zero hr)
  have he : (f.mapMatrix D).rank = Fintype.card s :=
    (Matrix.linearIndependent_rows_of_det_ne_zero hdet).rank_matrix
  rw [← hcard,← he]
  exact rank_submatrix_le (J.map f) r (Subtype.val : s → n)

theorem preimage_cost (C : (R → E) →ₗ[E] (m → E)) (D : Submodule E (m → E)) :
    Fintype.card R + finrank E D ≤ finrank E (D.comap C) + Fintype.card m := by
  let F := D.mkQ.comp C
  have he : LinearMap.ker F = D.comap C := by
    ext x
    simp [F,Submodule.Quotient.mk_eq_zero]
  have h₁ := F.finrank_range_add_finrank_ker
  have h₂ := D.finrank_quotient_add_finrank
  have h₃ := (LinearMap.range F).finrank_le
  rw [he,finrank_pi] at h₁
  rw [finrank_pi] at h₂
  omega

def available (A J : Matrix m n K) (z : E) (C : (R → E) →ₗ[E] (m → E)) :=
  (LinearMap.range (A.map (algebraMap K E) - z • J.map (algebraMap K E)).mulVecLin).comap C

/-- All the reduced monomial representatives can be used at once.
The map sending a row to the quotient need not be injective. -/
theorem available_bound (A J : Matrix m n K) {z : E} (hz : Transcendental K z)
    (C : (R → E) →ₗ[E] (m → E)) {h h' : ℕ} (hJ : Fintype.card m + h' ≤ J.rank + h) :
    Fintype.card R + h' ≤ finrank E (available A J z C) + h := by
  have h₁ := (scalar_rank J (algebraMap K E)).trans (pencil_rank A J hz)
  have h₂ := preimage_cost C
    (LinearMap.range (A.map (algebraMap K E) - z • J.map (algebraMap K E)).mulVecLin)
  unfold available
  unfold Matrix.rank at h₁ hJ
  omega

end EBlocks
