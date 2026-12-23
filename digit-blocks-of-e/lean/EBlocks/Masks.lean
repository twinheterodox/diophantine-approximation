module
public import EBlocks.WeightUnits
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι]

def mask (p : ι → Prop) [DecidablePred p] : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) where
  toFun x i := if p i then x i else 0
  map_add' x y := by ext i; by_cases h : p i <;> simp [h]
  map_smul' r x := by ext i; by_cases h : p i <;> simp [h]

def tier (G : Matrix ι ι ℤ) (β : ι → ℝ) (k : Fin 1655) : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) :=
  (mask fun i => k.val < unitsOf (β i)).comp (G.map (Int.castRingHom ℚ)).mulVecLin

theorem tier_bound (G : Matrix ι ι ℤ) (β : ι → ℝ) (k : Fin 1655) :
    finrank ℚ ((⊤ : Submodule ℚ (ι → ℚ)).map (tier G β k)) ≤
      #{i | k.val < unitsOf (β i)} := by
  let p := fun i => k.val < unitsOf (β i)
  let f : ({i // p i} → ℚ) →ₗ[ℚ] (ι → ℚ) :=
    { toFun := fun x i => if h : p i then x ⟨i,h⟩ else 0
      map_add' := by intro x y; ext i; by_cases h : p i <;> simp [h]
      map_smul' := by intro r x; ext i; by_cases h : p i <;> simp [h] }
  have he : LinearMap.range (tier G β k) ≤ LinearMap.range f := by
    rintro _ ⟨x,rfl⟩
    refine ⟨fun i => ((G.map (Int.castRingHom ℚ)).mulVecLin x) i.val,?_⟩
    ext i
    by_cases h : k.val < unitsOf (β i) <;> simp [tier,f,mask,p,h]
  rw [Submodule.map_top]
  apply (Submodule.finrank_mono he).trans
  apply (LinearMap.finrank_range_le f).trans
  rw [finrank_pi,Fintype.card_subtype]

theorem tier_count {u : ℕ} (hu : u ≤ 1655) :
    (∑ k : Fin 1655, if k.val < u then (1:ℤ) else 0) = u := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < u then (1:ℤ) else 0),sum_boole]
  have h : (range 1655).filter (fun k => k < u) = range u := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  rw [h,card_range]

theorem tier_cost (G : Matrix ι ι ℤ) {β : ι → ℝ} (hw : ∀ i, ValidWeight (β i)) :
    rowCost (tier G β) (fun _ => 1) ⊤ ≤ ∑ i, (unitsOf (β i):ℤ) := by
  have he : (∑ i, (unitsOf (β i):ℤ)) =
      ∑ k : Fin 1655, ∑ i, if k.val < unitsOf (β i) then (1:ℤ) else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (tier_count (units_eq (hw i)).2.2).symm
  rw [he,rowCost]
  refine sum_le_sum fun k _ => ?_
  rw [sum_boole,Nat.cast_one,one_mul]
  exact_mod_cast tier_bound G β k

end EBlocks
