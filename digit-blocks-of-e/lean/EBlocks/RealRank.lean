module
public import EBlocks.Linearize
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem extend_twice {x : ι → ℚ} :
    extendVec ℂ x = extendVec ℂ (extendVec ℝ x) := by
  ext; simp [extendVec]

theorem specialize_matrix (A : Matrix ι ι ℚ) (p : ℝ[X]) (x : ι → ℚ) :
    (aeval (A.map (algebraMap ℚ ℂ)) (p.map (algebraMap ℝ ℂ))) *ᵥ extendVec ℂ x =
      extendVec ℂ ((aeval (A.map (algebraMap ℚ ℝ)) p) *ᵥ extendVec ℝ x) := by
  let f := algebraMap ℝ ℂ
  have he : f.mapMatrix.comp (algebraMap ℝ (Matrix ι ι ℝ)) =
      (algebraMap ℂ (Matrix ι ι ℂ)).comp f := by
    ext r i j
    simp [Algebra.algebraMap_eq_smul_one,Matrix.one_apply]; split <;> simp
  have ha : f.mapMatrix (A.map (algebraMap ℚ ℝ)) = A.map (algebraMap ℚ ℂ) := by
    ext; simp [f]
  rw [← ha,← map_aeval_eq_aeval_map he.symm,extend_twice]
  ext i
  simp [extendVec,mulVec,dotProduct,f]

theorem real_rank (A : Matrix ι ι ℚ) (S : ℕ → Set ι) (U : Set ι)
    (I : Submodule ℚ (ι → ℚ)) (s : ℕ) (hs : S s = Set.univ) (hm : Monotone S)
    (ha : ∀ n < s, (axes (S n)).map A.mulVecLin ≤ axes (S (n+1)))
    (hb : ∀ n < s, (discard I (S n) U).map A.mulVecLin ≤ discard I (S (n+1)) U)
    (p : ℝ[X]) (hp : p ≠ 0) (he : p.natDegree = s)
    (ht : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → Transcendental ℚ z)
    (V : Submodule ℝ (ι → ℝ))
    (hv : ∀ x ∈ discard I (S s) U, extendVec ℝ x ∈ V)
    (hw : ∀ x ∈ axes (S 0), aeval (A.map (algebraMap ℚ ℝ)) p *ᵥ extendVec ℝ x ∈ V) :
    Fintype.card ι + finrank ℚ ((axes (S 0 \ U)).map I.mkQ) ≤
      finrank ℝ V + finrank ℚ ((axes (S s \ U)).map I.mkQ) := by
  let D := fun i => axes (S i)
  let R := fun i => discard I (S i) U
  let r := fun i => finrank ℚ ((axes (S i \ U)).map I.mkQ)
  have hd : Monotone D := fun _ _ h => axes_mono (hm h)
  have hr : Monotone R := fun _ _ h => sup_le_sup
    (inf_le_inf_right _ (hd h)) (axes_mono (Set.inter_subset_inter_left _ (hm h)))
  have hi : ∀ n, R n ≤ D n := fun _ => sup_le inf_le_left (axes_mono Set.inter_subset_left)
  have hl := (factor_rank A D R r s hd hr hi ha hb
    (fun i _ => discard_cost I U (hm (Nat.le_succ i))) s le_rfl (p.map (algebraMap ℝ ℂ))
    (map_ne_zero hp) (by rw [natDegree_map,he]) ht).2
  have hc : finrank ℚ (D s) = Fintype.card ι := by
    rw [show D s = ⊤ by simp [D,hs,axes_full],finrank_top,finrank_pi]
  rw [hc] at hl
  refine hl.trans (Nat.add_le_add_right (le_trans ?_ (extend_upper (E := ℂ) V)) _)
  apply Submodule.finrank_mono
  apply sup_le
  · rw [map_le_iff_le_comap]
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [SetLike.mem_coe,mem_comap,mulVecLin_apply,specialize_matrix]
    exact extend_mem (hw _ hx)
  · apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [extend_twice]; exact extend_mem (hv _ hx)

end EBlocks
