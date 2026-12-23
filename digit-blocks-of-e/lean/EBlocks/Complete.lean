module
public import EBlocks.Lift
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def fillRows (a : κ → ι → ℤ) (τ : ι → κ ⊕ ι) : Matrix ι ι ℤ :=
  .of fun i => Sum.elim a (fun j => Pi.single j 1) (τ i)

def Covers (τ : ι → κ ⊕ ι) : Prop :=
  Function.Injective τ ∧ ∀ k, Sum.inl k ∈ Set.range τ

omit [Fintype κ] in
theorem complete_rows (a : κ → ι → ℤ) (hi : LinearIndependent ℚ (fun i j => (a i j:ℚ))) :
    ∃ τ : ι → κ ⊕ ι, Covers τ ∧ (fillRows a τ).det ≠ 0 := by
  let b : κ ⊕ ι → ι → ℤ := Sum.elim a (fun j => Pi.single j 1)
  let v : κ ⊕ ι → ι → ℚ := fun i j => (b i j:ℚ)
  have hu : LinearIndepOn ℚ v (Set.range Sum.inl) :=
    (linearIndepOn_range_iff Sum.inl_injective v).mpr hi
  obtain ⟨s,_,hs,hspan,hind⟩ := exists_linearIndepOn_extension hu (Set.subset_univ _)
  let : Finite s := hind.linearIndependent.finite_of_isNoetherian
  let : Fintype s := Fintype.ofFinite s
  have he : span ℚ (v '' s) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have hsum : x = ∑ j, x j • v (Sum.inr j) := by
      ext i
      simp [v,b,Finset.sum_apply,Pi.single_apply]
    rw [hsum]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (hspan ⟨Sum.inr j,Set.mem_univ _,rfl⟩))
  rw [Set.image_eq_range] at he
  have hc : Fintype.card s = Fintype.card ι := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hind.linearIndependent,Set.finrank,he,
      finrank_top,finrank_pi]
  let e := Fintype.equivOfCardEq hc.symm
  let τ (j : ι) := (e j).val
  have hcov : Covers τ := by
    refine ⟨Subtype.val_injective.comp e.injective,fun k => ?_⟩
    let j : s := ⟨Sum.inl k,hs ⟨k,rfl⟩⟩
    exact ⟨e.symm j,congrArg Subtype.val (e.apply_symm_apply j)⟩
  let f := Int.castRingHom ℚ
  have hl : LinearIndependent ℚ (f.mapMatrix (fillRows a τ)).row :=
    hind.linearIndependent.comp e e.injective
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hl)
  refine ⟨τ,hcov,fun h => hd.ne_zero ?_⟩
  rw [← RingHom.map_det,h,map_zero]

theorem filled_sum {τ : ι → κ ⊕ ι} (hτ : Covers τ) (w : κ → ℝ) (t : ℝ) :
    ∑ i, Sum.elim w (fun _ => t) (τ i) =
      ∑ k, w k + ((Fintype.card ι:ℝ) - Fintype.card κ)*t := by
  let g : κ ⊕ ι → ℝ := Sum.elim (fun k => w k-t) (fun _ => 0)
  have h : ∑ i, (Sum.elim w (fun _ => t) (τ i) - t) = ∑ j, g j := by
    apply Fintype.sum_of_injective τ hτ.1
    · rintro (k|j) hk
      · exact (hk (hτ.2 k)).elim
      · rfl
    · intro i
      cases τ i <;> simp [g]
  rw [Fintype.sum_sum_type] at h
  simp [g,sum_sub_distrib] at h
  linarith

end EBlocks
