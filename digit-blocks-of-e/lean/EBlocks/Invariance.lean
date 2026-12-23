module
public import EBlocks.TierRows
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] {M : ℕ}
  {a : ι → ℕ} {S : Submodule ℚ (ι → ℚ)} {H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)}

theorem rows_cost (m : ℕ) (G : Matrix ι ι ℤ) (β : ι → ℝ) {u : ρ → ι}
    (hc : Fintype.card ρ = finrank ℚ S)
    (hu : rowCost (tier G β) (fun _ => 1) S = ∑ i, (unitsOf (β (u i)):ℤ)) :
    (∑ i, (vanishing (Fintype.card ι) m (β (u i)):ℤ)) + m * gain G β S =
      (orderAt (Fintype.card ι) m:ℤ) * Fintype.card ρ := by
  simp only [gain,score,hu,vanishing,orderAt,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    sum_add_distrib,← sum_mul, sum_const, card_univ, nsmul_eq_mul,hc,finrank_pi]
  ring

def stepQ (M : ℕ) (a : ι → ℕ) :
    (Fin M × ι → ℚ) →ₗ[ℚ] (Fin M × ι → ℚ) where
  toFun x p := (if h : p.1.val + 1 < M then x (⟨p.1.val+1,h⟩,p.2) else 0) - a p.2 * x p
  map_add' x y := by ext p; simp; split <;> ring
  map_smul' r x := by ext p; simp; split <;> ring

def coeffIn (S : Submodule ℚ (ι → ℚ)) (x : Fin M × ι → ℚ) : Prop :=
  ∀ q : Fin M, (fun i => x (q,i)) ∈ S

theorem step_in (hs : splitSpace (blockMap a) S) {x : Fin M × ι → ℚ}
    (hx : coeffIn S x) : coeffIn S (stepQ M a x) := by
  intro q
  have hm := diag_mem hs (fun n => n) (hx q)
  by_cases h : q.val+1 < M
  · simp [stepQ,h]; exact S.sub_mem (hx ⟨q.val+1,h⟩) hm
  · simp [stepQ,h]; exact S.neg_mem hm

omit [Fintype ι] in
theorem iter_cast (x : Fin M × ι → ℤ) (a : ι → ℕ) (n : ℕ) :
    (stepQ M a ^ n) (fun p => (x p:ℚ)) = fun p => ((nextC a)^[n] x p:ℚ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,Function.iterate_succ_apply']
    ext p
    simp [stepQ,nextC]
    split <;> simp

omit [Fintype ι] in
theorem induced (a : ι → ℕ) (hh : Function.Bijective (H.comp S.subtype)) :
    ∃ A : Matrix ρ ρ ℚ, ∀ x ∈ S, A *ᵥ H x = H (fun i => -(a i:ℚ) * x i) := by
  let e := LinearEquiv.ofBijective _ hh
  let N : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) :=
    {toFun := fun x i => -(a i:ℚ) * x i
     map_add' := by intro x y; ext; simp [mul_add]
     map_smul' := by intro r x; ext; simp; ring}
  refine ⟨LinearMap.toMatrix' (H.comp (N.comp (S.subtype.comp e.symm.toLinearMap))),?_⟩
  intro x hx
  rw [LinearMap.toMatrix'_mulVec]
  change H (N (e.symm (e ⟨x,hx⟩)).val) = _
  rw [e.symm_apply_apply]
  rfl

end EBlocks
