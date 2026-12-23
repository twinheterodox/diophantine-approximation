module
public import EBlocks.Orbit
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
@[expose] public section
noncomputable section
namespace EBlocks
open Matrix Polynomial LinearMap
open scoped Classical

variable {m n l : Type} [Fintype m] [Fintype n] [Fintype l]
  {K E : Type} [Field K] [Field E] [Algebra K E]

theorem split_matrix (J : Matrix m n K) :
    ∃ B : Matrix n m K, J * B * J = J := by
  let f := J.toLin'
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨h,hh⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  refine ⟨toMatrix' (g.comp h),?_⟩
  apply Matrix.toLin'.injective
  rw [toLin'_mul,toLin'_mul,toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  have hl : h (f x) = f.rangeRestrict x := DFunLike.congr_fun hh (f.rangeRestrict x)
  have hr := DFunLike.congr_fun hg (f.rangeRestrict x)
  change f (g (h (f x))) = f x
  rw [hl]
  exact congrArg Subtype.val hr

theorem det_transcendental (M : Matrix m m K) {z : E} (hz : Transcendental K z) :
    (M.map (algebraMap K E) - z • 1).det ≠ 0 := by
  have he : aeval z M.charpoly ≠ 0 := fun h =>
    M.charpoly_monic.ne_zero (transcendental_iff.mp hz _ h)
  rw [aeval_def,← eval_map,← charpoly_map,eval_charpoly] at he
  have hs : scalar m z = z • (1 : Matrix m m E) := by
    ext i j
    by_cases e : i = j <;> simp [e]
  rw [hs] at he
  rw [← neg_sub,det_neg]
  exact mul_ne_zero (by simp) he

/-- Rectangular pencil rank, with no injectivity hypothesis on J.
A partial inverse reduces the problem to a single characteristic polynomial. -/
theorem pencil_rank (A J : Matrix m n K) {z : E} (hz : Transcendental K z) :
    (J.map (algebraMap K E)).rank ≤
      (A.map (algebraMap K E) - z • J.map (algebraMap K E)).rank := by
  obtain ⟨B,hb⟩ := split_matrix J
  let f := algebraMap K E
  have hb' : J.map f * B.map f * J.map f = J.map f := by
    rw [← Matrix.map_mul,← Matrix.map_mul,hb]
  have he : ((A*B).map f - z • 1) * J.map f =
      (A.map f - z • J.map f) * B.map f * J.map f := by
    rw [Matrix.map_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
      Matrix.sub_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,hb']
  calc
    _ = (((A*B).map f - z • 1) * J.map f).rank :=
      (rank_mul_eq_right_of_det_ne_zero _ _ (det_transcendental (A*B) hz)).symm
    _ = _ := congrArg Matrix.rank he
    _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)

/-- Codimension losses add under composition. -/
theorem compose_loss (A : Matrix m n K) (B : Matrix n l K) {d e : ℕ}
    (ha : Fintype.card m ≤ A.rank+d) (hb : Fintype.card n ≤ B.rank+e) :
    Fintype.card m ≤ (A*B).rank+(d+e) := by
  have := rank_mul_ge A B
  omega

end EBlocks
