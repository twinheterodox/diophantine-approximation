module
public import EBlocks.Stack
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {a : ι → ℕ} {S : Submodule ℚ (ι → ℚ)}

theorem stack_dim (G : Matrix ι ι ℤ) (β : ι → ℝ) (m : ℕ)
    (hs : splitSpace (blockMap a) S) :
    (m:ℤ)*gain G β S ≤ finrank ℚ (LinearMap.ker (stack G β m (orderAt (Fintype.card ι) m) hs)) := by
  let U := Fintype.card ι
  let M := orderAt U m
  let f := stack G β m M hs
  have hc := (LinearMap.range f).finrank_le
  simp only [finrank_prod,finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,← Finset.mul_sum] at hc
  have hd := f.finrank_range_add_finrank_ker
  rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hd
  have hi : M * finrank ℚ S ≤ m*finrank ℚ S + 2*U*m *
      (∑ k, finrank ℚ (S.map (tier G β k))) + finrank ℚ f.ker := by
    rw [← hd]
    exact Nat.add_le_add_right hc _
  have hi' : (M:ℤ)*finrank ℚ S ≤ (m:ℤ)*finrank ℚ S + 2*(U:ℤ)*m *
      (∑ k, (finrank ℚ (S.map (tier G β k)):ℤ)) + finrank ℚ f.ker := by exact_mod_cast hi
  change (m:ℤ)*gain G β S ≤ (finrank ℚ f.ker:ℤ)
  simp only [gain,score,finrank_pi,rowCost,Nat.cast_one,one_mul]
  unfold M orderAt at hi'
  push_cast at hi'
  unfold U at hi'
  linear_combination (norm := ring_nf) hi'
  exact sub_nonpos.mpr le_rfl

def padeSpace (G : Matrix ι ι ℤ) (a : ι → ℕ) (β : ι → ℝ) (m : ℕ) :=
  LinearMap.ker (vanishMap G a β m (orderAt (Fintype.card ι) m))

theorem pade_lower (G : Matrix ι ι ℤ) {β : ι → ℝ} (hw : ∀ i, ValidWeight (β i))
    (m : ℕ) (hs : splitSpace (blockMap a) S) :
    (m:ℤ)*gain G β S ≤ finrank ℚ (padeSpace G a β m) := by
  let M := orderAt (Fintype.card ι) m
  let K := LinearMap.ker (stack G β m M hs)
  let i := LinearMap.codRestrict (padeSpace G a β m) ((pack M S).domRestrict K)
    (fun x => LinearMap.mem_ker.mpr (stack_kernel G hw hs x.val (LinearMap.mem_ker.mp x.property)))
  have hi : Function.Injective i := by
    intro x y he
    exact Subtype.ext (pack_injective (congrArg Subtype.val he))
  exact (stack_dim G β m hs).trans (by exact_mod_cast LinearMap.finrank_le_finrank_of_injective hi)

end EBlocks
