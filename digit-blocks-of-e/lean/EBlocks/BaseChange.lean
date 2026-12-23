module
public import EBlocks.MainE
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {K E ι : Type} [Field K] [Field E] [Algebra K E] [Fintype ι]

def extendVec (E : Type) [Field E] [Algebra K E] : (ι → K) →ₗ[K] (ι → E) where
  toFun x i := algebraMap K E (x i)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp [Algebra.smul_def]

def extended (E : Type) [Field E] [Algebra K E] (D : Submodule K (ι → K)) :=
  span E (extendVec E '' (D : Set (ι → K)))

omit [Fintype ι] in
theorem extend_mem {D : Submodule K (ι → K)} {x} (hx : x ∈ D) :
    extendVec E x ∈ extended E D := subset_span ⟨x,hx,rfl⟩

omit [Fintype ι] in
theorem extend_mono {D R : Submodule K (ι → K)} (h : D ≤ R) : extended E D ≤ extended E R :=
  span_mono (Set.image_mono h)

theorem extend_upper (D : Submodule K (ι → K)) : finrank E (extended E D) ≤ finrank K D := by
  let M := D.map (extendVec E)
  have hg : M.FG := Module.Finite.iff_fg.mp inferInstance
  exact (M.finrank_span_le_finrank hg).trans (Submodule.finrank_map_le _ _)

theorem mixed_pencil (D R : Submodule K (ι → K)) (A : Matrix ι ι K) {z : E}
    (hz : Transcendental K z) :
    finrank K (D ⊔ R : Submodule K (ι → K)) ≤
      finrank E ((extended E D).map (A.map (algebraMap K E) - z • 1).mulVecLin ⊔ extended E R :
        Submodule E (ι → E)) := by
  let b : D ⊕ R → ι → K := Sum.elim Subtype.val Subtype.val
  let a : D ⊕ R → ι → K := Sum.elim (fun x => A *ᵥ x.val) (fun _ => 0)
  obtain ⟨s,hi,hs⟩ := basis_indices b
  let : Finite s := hi.finite
  let := Fintype.ofFinite s
  let J : Matrix ι s K := Matrix.of fun i j => b j i
  let B : Matrix ι s K := Matrix.of fun i j => a j i
  have hJ : finrank K (D ⊔ R : Submodule K (ι → K)) ≤ J.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    change _ ≤ finrank K (span K (Set.range fun j : s => b j.val))
    rw [hs]
    apply Submodule.finrank_mono
    exact sup_le (fun x hx => subset_span ⟨.inl ⟨x,hx⟩,rfl⟩)
      (fun x hx => subset_span ⟨.inr ⟨x,hx⟩,rfl⟩)
  refine (hJ.trans ((scalar_rank J (algebraMap K E)).trans (pencil_rank B J hz))).trans ?_
  rw [Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨⟨u,hu⟩,rfl⟩
  change extendVec E (a u) - z • extendVec E (b u) ∈ _
  cases u with
  | inl x =>
    apply Submodule.mem_sup_left
    refine ⟨extendVec E x.val,extend_mem x.property,?_⟩
    rw [mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec]
    congr 1
    ext i
    simp [mulVec,dotProduct,extendVec,a]
  | inr y =>
    apply Submodule.mem_sup_right
    change extendVec E (0 : ι → K) - z • extendVec E y.val ∈ _
    rw [map_zero,zero_sub]
    exact neg_mem (Submodule.smul_mem _ _ (extend_mem y.property))

theorem extend_lower (D : Submodule K (ι → K)) : finrank K D ≤ finrank E (extended E D) := by
  obtain ⟨s,hi,hs⟩ := basis_indices (Subtype.val : D → ι → K)
  let : Finite s := hi.finite
  let := Fintype.ofFinite s
  let J : Matrix ι s K := Matrix.of fun i j => j.val.val i
  have hJ : finrank K D ≤ J.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    change _ ≤ finrank K (span K (Set.range fun j : s => j.val.val))
    rw [hs]
    exact Submodule.finrank_mono (fun x hx => subset_span ⟨⟨x,hx⟩,rfl⟩)
  refine (hJ.trans (scalar_rank J (algebraMap K E))).trans ?_
  rw [Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨u,rfl⟩
  exact extend_mem u.val.property

end EBlocks
