module
public import EBlocks.Best
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {M m : ℕ} {a : ι → ℕ} {S : Submodule ℚ (ι → ℚ)}

theorem diag_mem (hs : splitSpace (blockMap a) S) (f : ℕ → ℚ) {x : ι → ℚ} (hx : x ∈ S) :
    (fun i => f (a i) * x i) ∈ S := by
  have he : (fun i => f (a i) * x i) = ∑ j ∈ univ.image a, f j • blockMap a j x := by
    ext i
    simp [Finset.sum_apply,blockMap,mul_ite]
  rw [he]
  exact Submodule.sum_mem _ fun j _ => S.smul_mem _ (hs j (Submodule.mem_map_of_mem hx))

def pack (M : ℕ) (S : Submodule ℚ (ι → ℚ)) :
    (Fin M → S) →ₗ[ℚ] (Fin M × ι → ℚ) where
  toFun x j := (x j.1).val j.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem pack_injective : Function.Injective (pack M S) := by
  intro x y h
  ext i j
  exact congrFun h (i,j)

/-- The order l derivative at zero in the factorial coefficient basis. -/
def jet (M : ℕ) (a : ι → ℕ) (l : ℕ) : (Fin M × ι → ℚ) →ₗ[ℚ] (ι → ℚ) where
  toFun x i := ∑ q : Fin M, (l.choose q.val:ℚ) * (-(a i:ℚ))^(l-q.val) * x (q,i)
  map_add' x y := by ext; simp [mul_add,sum_add_distrib]
  map_smul' r x := by
    ext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem jet_mem (hs : splitSpace (blockMap a) S) (l : ℕ) (x : Fin M → S) :
    jet M a l (pack M S x) ∈ S := by
  have he : jet M a l (pack M S x) = ∑ q : Fin M,
      fun i => (l.choose q.val:ℚ) * (-(a i:ℚ))^(l-q.val) * (x q).val i := by
    ext i
    simp [jet,pack,Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ fun q _ =>
    diag_mem hs (fun k => (l.choose q.val:ℚ) * (-(k:ℚ))^(l-q.val)) (x q).property

def vanishMap (G : Matrix ι ι ℤ) (a : ι → ℕ) (β : ι → ℝ) (m M : ℕ) :
    (Fin M × ι → ℚ) →ₗ[ℚ] ((Σ i, Fin (vanishing (Fintype.card ι) m (β i))) → ℚ) :=
  LinearMap.pi fun p => (LinearMap.proj p.1).comp
    ((G.map (Int.castRingHom ℚ)).mulVecLin.comp (jet M a p.2.val))

end EBlocks
