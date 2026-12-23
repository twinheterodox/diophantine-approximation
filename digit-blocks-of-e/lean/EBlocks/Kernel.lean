module
public import EBlocks.FreeColumns
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ℕ} {H : ℝ}

def solutions (f : ℤ[X] →+* ℝ) (A : Matrix ι κ ℤ[X]) (N : ℕ) (H : ℝ) : Set (κ → ℝ) :=
  {x | (A.map f) *ᵥ x = 0 ∧ ∃ p : κ → ℤ[X], x = f ∘ p ∧
    ∀ i, CoeffBound (p i) N (exp ((N:ℝ)^2*H))}

theorem affine_kernel (f : ℤ[X] →+* ℝ) (hn : 100 ≤ N) (hh : 1 ≤ H)
    (hn' : Fintype.card ι ≤ N) (A : Matrix ι κ ℤ[X])
    (ha : ∀ i j, AffineSize (A i j) (exp H+N+3)) :
    span ℝ (solutions f A N H) = LinearMap.ker (A.map f).mulVecLin := by
  let L := (A.map f).mulVecLin
  let e (j : κ) : κ → ℝ := Pi.single j 1
  have he (j : κ) : L (e j) = f ∘ A.col j := Matrix.mulVec_single_one (A.map f) j
  obtain ⟨s,hi,hs⟩ := basis_indices (fun j => f ∘ A.col j)
  apply kernel_free L s
  · apply span_le.mpr
    intro x hx
    exact hx.1
  · change LinearIndependent ℝ (fun i : s => L (e i))
    simp_rw [he]
    exact hi
  intro j hj
  have hm : f ∘ A.col j ∈ span ℝ (Set.range (fun i : s => f ∘ A.col i)) := by
    rw [hs]; exact subset_span ⟨j,rfl⟩
  obtain ⟨d,c,hd,hd',hc,h⟩ := affine_coordinates f hn hh hn' (fun i : s => A.col i) (A.col j)
    (fun i k => ha k i) (fun k => ha k j) hi hm
  let z := ∑ i : s, f (c i) • e i
  have hz : z ∈ span ℝ (Set.range (fun i : s => e i)) :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i,rfl⟩))
  have hk : f d • e j - z ∈ solutions f A N H := by
    constructor
    · change L (f d • e j - z) = 0
      unfold z
      rw [map_sub,map_smul,map_sum]
      simp_rw [map_smul,he,h,sub_self]
    · let p := fun i : κ => (Pi.single j d : κ → ℤ[X]) i -
        ∑ k : s, (Pi.single (k:κ) (c k) : κ → ℤ[X]) i
      refine ⟨p,?_,relation_coeff s hj hd' hc⟩
      ext i
      simp [p,e,z,Finset.sum_apply,Pi.single_apply,apply_ite f]
  apply (Submodule.smul_mem_iff _ hd).mp
  exact mem_sup.mpr ⟨_,subset_span hk,_,hz,sub_add_cancel _ _⟩

end EBlocks
