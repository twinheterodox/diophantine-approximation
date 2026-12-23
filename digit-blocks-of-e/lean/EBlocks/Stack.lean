module
public import EBlocks.Jets
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {M m : ℕ} {a : ι → ℕ} {S : Submodule ℚ (ι → ℚ)}

def stack (G : Matrix ι ι ℤ) (β : ι → ℝ) (m M : ℕ) (hs : splitSpace (blockMap a) S) :
    (Fin M → S) →ₗ[ℚ] ((Fin m → S) ×
      ((k : Fin 1655) → Fin (2*Fintype.card ι*m) → S.map (tier G β k))) :=
  (LinearMap.pi fun i : Fin m =>
    LinearMap.codRestrict S ((jet M a i.val).comp (pack M S)) (jet_mem hs i.val)).prod
    (LinearMap.pi fun k => LinearMap.pi fun j =>
      let l := m + k.val*(2*Fintype.card ι*m) + j.val
      LinearMap.codRestrict (S.map (tier G β k))
        ((tier G β k).comp ((jet M a l).comp (pack M S)))
        (fun x => Submodule.mem_map_of_mem (jet_mem hs l x)))

theorem segment {l u n : ℕ} (hu : u ≤ 1655) (h : m ≤ l) (hl : l < m + u*n) :
    ∃ k : Fin 1655, ∃ j : Fin n, k.val < u ∧ l = m + k.val*n + j.val := by
  have hn : 0 < n := by
    by_contra! hn
    rw [show n = 0 by omega,mul_zero] at hl
    omega
  have hk := (Nat.div_lt_iff_lt_mul hn).mpr (show l-m < u*n by omega)
  refine ⟨⟨_,hk.trans_le hu⟩,⟨_,Nat.mod_lt (l-m) hn⟩,hk,?_⟩
  simp only
  rw [Nat.mul_comm ((l-m)/n)]
  have := Nat.mod_add_div (l-m) n
  omega

theorem stack_kernel (G : Matrix ι ι ℤ) {β : ι → ℝ} (hw : ∀ i, ValidWeight (β i))
    (hs : splitSpace (blockMap a) S) (x : Fin M → S) (hx : stack G β m M hs x = 0) :
    vanishMap G a β m M (pack M S x) = 0 := by
  ext ⟨i,l⟩
  change (G.map (Int.castRingHom ℚ)).mulVecLin (jet M a l.val (pack M S x)) i = 0
  by_cases h : l.val < m
  · have he : jet M a l.val (pack M S x) = 0 :=
      congrArg Subtype.val (congrFun (congrArg Prod.fst hx) ⟨l.val,h⟩)
    rw [he,map_zero]
    rfl
  obtain ⟨k,j,hk,he⟩ := segment (units_eq (hw i)).2.2 (le_of_not_gt h) l.isLt
  have he' : tier G β k (jet M a (m + k.val*(2*Fintype.card ι*m) + j.val) (pack M S x)) = 0 :=
    congrArg Subtype.val (congrFun (congrFun (congrArg Prod.snd hx) k) j)
  rw [← he] at he'
  simpa only [tier,LinearMap.comp_apply,mask,LinearMap.coe_mk,AddHom.coe_mk,hk,ite_true,Pi.zero_apply]
    using congrFun he' i

end EBlocks
