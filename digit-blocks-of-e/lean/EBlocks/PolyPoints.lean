module
public import EBlocks.FactorialPoly
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι ρ : Type} {M : ℕ}

def atPoint (M : ℕ) (t : ℚ) : (Fin M × ι → ℚ) →ₗ[ℚ] (ι → ℚ) where
  toFun x := ∑ q : Fin M, (eval t (monF q)) • (fun i => x (q,i))
  map_add' x y := by
    ext i
    simp [Finset.sum_apply,mul_add,sum_add_distrib]
  map_smul' r x := by
    ext i
    simp [Finset.sum_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem poly_at (H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)) (x : Fin M × ι → ℚ) (j : ρ) (t : ℚ) :
    eval t (polyCol H x j) = H (atPoint M t x) j := by
  simp [atPoint,polyCol,eval_finsetSum,Finset.sum_apply,mul_comm]

theorem at_zero (a : ι → ℕ) (x : Fin M × ι → ℚ) :
    atPoint M 0 x = jet M a 0 x := by
  ext j
  simp only [atPoint,jet,LinearMap.coe_mk, AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : q.val = 0
  · simp [monF,h]
  · simp [monF,zero_pow h,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero h)]

theorem at_one (x : Fin M × ι → ℤ) :
    (M.factorial:ℚ) • atPoint M 1 (fun p => (x p:ℚ)) = fun j => (evaluated x j:ℚ) := by
  ext j
  rw [evaluated,Int.cast_sum]
  simp only [atPoint,LinearMap.coe_mk,AddHom.coe_mk, Pi.smul_apply,smul_eq_mul,Finset.sum_apply,monF, eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,mul_sum, Int.cast_mul,Int.cast_natCast]
  refine sum_congr rfl fun q _ => ?_
  rw [Nat.cast_div (Nat.factorial_dvd_factorial q.isLt.le) (by positivity)]
  ring

theorem at_in {S : Submodule ℚ (ι → ℚ)} {x : Fin M × ι → ℚ} (hx : coeffIn S x) (t : ℚ) :
    atPoint M t x ∈ S := by
  simp only [atPoint,LinearMap.coe_mk,AddHom.coe_mk]
  exact Submodule.sum_mem _ fun q _ => S.smul_mem _ (hx q)

theorem powers_in [Fintype ι] {a : ι → ℕ} {V : Submodule ℚ (Fin M × ι → ℚ)}
    {x : Fin M × ι → ℚ} (hx : x ∈ V) (d : ℕ) :
    coeffIn (splitHull a V) ((stepQ M a ^ d) x) := by
  induction d with
  | zero => exact hull_contains hx a
  | succ d ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact step_in (split_hull _ _) ih

end EBlocks
