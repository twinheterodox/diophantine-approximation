module
public import EBlocks.BaseChange
public import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical

variable {K E ι : Type} [Field K] [Field E] [Algebra K E] [Fintype ι]

theorem factor_map (A : Matrix ι ι K) {D R : Submodule K (ι → K)}
    (h : D ≤ R) (ha : D.map A.mulVecLin ≤ R) (z : E) :
    (extended E D).map (A.map (algebraMap K E) - z • 1).mulVecLin ≤ extended E R := by
  rw [map_le_iff_le_comap]
  apply span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  rw [SetLike.mem_coe,mem_comap,mulVecLin_apply,sub_mulVec,smul_mulVec,one_mulVec]
  refine sub_mem ?_ (Submodule.smul_mem _ _ (extend_mem (h hx)))
  have he : A.map (algebraMap K E) *ᵥ extendVec E x = extendVec E (A *ᵥ x) := by
    ext i
    simp [mulVec,dotProduct,extendVec]
  rw [he]
  exact extend_mem (ha ⟨x,hx,rfl⟩)

variable [IsAlgClosed E]

theorem factor_rank (A : Matrix ι ι K) (D R : ℕ → Submodule K (ι → K)) (r : ℕ → ℕ)
    (s : ℕ) (hd : Monotone D) (hr : Monotone R) (hi : ∀ n, R n ≤ D n)
    (ha : ∀ n < s, (D n).map A.mulVecLin ≤ D (n+1))
    (hb : ∀ n < s, (R n).map A.mulVecLin ≤ R (n+1))
    (hc : ∀ n < s, finrank K (D (n+1)) + r n ≤
      finrank K (D n ⊔ R (n+1) : Submodule K (ι → K)) + r (n+1))
    (n : ℕ) (hn : n ≤ s) (p : E[X]) (hp : p ≠ 0) (he : p.natDegree = n)
    (ht : ∀ z, p.IsRoot z → Transcendental K z) :
    let V := (extended E (D 0)).map (aeval (A.map (algebraMap K E)) p).mulVecLin ⊔
      extended E (R n)
    V ≤ extended E (D n) ∧ finrank K (D n) + r 0 ≤ finrank E V + r n := by
  let B := A.map (algebraMap K E)
  induction n generalizing p with
  | zero =>
    have hc0 := eq_C_of_natDegree_eq_zero he
    have hx : p.coeff 0 ≠ 0 := fun h => hp (hc0.trans (by simp [h]))
    have hf : (extended E (D 0)).map (aeval B p).mulVecLin = extended E (D 0) := by
      rw [hc0,aeval_C, Algebra.algebraMap_eq_smul_one]
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        rw [mulVecLin_apply,smul_mulVec,one_mulVec]
        exact Submodule.smul_mem _ _ hy
      · intro h
        refine ⟨(p.coeff 0)⁻¹ • x, Submodule.smul_mem _ _ h,?_⟩
        rw [mulVecLin_apply,smul_mulVec,one_mulVec,smul_inv_smul₀ hx]
    dsimp only
    rw [hf,sup_eq_left.mpr (extend_mono (hi 0))]
    exact ⟨le_rfl,Nat.add_le_add_right (extend_lower _) _⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p (by rw [degree_eq_natDegree hp,he]; exact_mod_cast Nat.succ_ne_zero n)
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hz
    have hne : q ≠ 0 := fun h => hp (by simp [hq,h])
    have hdeg : q.natDegree = n := by
      rw [hq,natDegree_mul (X_sub_C_ne_zero z) hne,natDegree_X_sub_C] at he
      omega
    obtain ⟨hsub,hl⟩ := ih (by omega) q hne hdeg fun y hy => ht y (by
      rw [hq,IsRoot.def,eval_mul,hy,mul_zero])
    let F := (B - z • 1).mulVecLin
    let U := (extended E (D 0)).map (aeval B q).mulVecLin
    have hf : (aeval B p).mulVecLin = F.comp (aeval B q).mulVecLin := by
      rw [hq,map_mul,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,mulVecLin_mul]
    dsimp only
    rw [hf,Submodule.map_comp]
    have hd' := factor_map A (hd (Nat.le_succ n)) (ha n hn) z
    have hr' := factor_map A (hr (Nat.le_succ n)) (hb n hn) z
    refine ⟨sup_le ((map_mono (le_sup_left.trans hsub)).trans hd') (extend_mono (hi _)),?_⟩
    have hg := rank_growth F hsub
      (show (U ⊔ extended E (R n)).map F ≤ U.map F ⊔ extended E (R (n+1)) by
        rw [Submodule.map_sup]; exact sup_le_sup le_rfl hr')
      (show (extended E (D n)).map F ⊔ extended E (R (n+1)) ≤
        (U.map F ⊔ extended E (R (n+1))) ⊔ (extended E (D n)).map F from
        sup_le le_sup_right (le_sup_right.trans le_sup_left))
    have hm := mixed_pencil (D n) (R (n+1)) A (ht z hz)
    have hu := extend_upper (E := E) (D n)
    have hx := hc n hn
    change finrank K _ + r 0 ≤ finrank E (U.map F ⊔ extended E (R (n+1)) : Submodule E (ι → E)) + _
    dsimp [U,F,B] at *
    omega
end EBlocks
