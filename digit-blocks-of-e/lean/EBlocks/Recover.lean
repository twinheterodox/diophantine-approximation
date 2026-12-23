module
public import EBlocks.Separate
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι ρ : Type} {M : ℕ}
  {H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)} {x : Fin M × ι → ℚ} {W : Submodule Fr (ρ → Fr)}

def constQ (ρ : Type) : (ρ → ℚ) →ₗ[ℚ] (ρ → Fr) where
  toFun v i := algebraMap ℚ Fr (v i)
  map_add' _ _ := by ext; simp
  map_smul' r v := by
    funext i
    exact map_rat_smul (algebraMap ℚ Fr) r (v i)

def rationalPart (H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)) (W : Submodule Fr (ρ → Fr)) :=
  (W.restrictScalars ℚ).comap ((constQ ρ).comp H)

theorem expand_col (H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)) (x : Fin M × ι → ℚ) :
    extendP ρ (polyCol H x) =
      ∑ q : Fin M, algebraMap ℚ[X] Fr (monF q) • constQ ρ (H (rowAt x q)) := by
  funext i
  simp only [extendP,polyCol,constQ,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
    map_sum,map_mul,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun q _ => by
    rw [mul_comm]; congr 1
    exact DFunLike.congr_fun (Subsingleton.elim ((algebraMap ℚ[X] Fr).comp (algebraMap ℚ ℚ[X])) (algebraMap ℚ Fr)) _

theorem recover_zero (hx : extendP ρ (polyCol H x) ∈ W)
    (ht : ∀ q : Fin M, 0 < q.val → rowAt x q ∈ rationalPart H W) :
    ∀ q : Fin M, rowAt x q ∈ rationalPart H W := by
  intro q
  by_cases hq : q.val = 0
  · rw [expand_col,← sum_erase_add _ _ (mem_univ q)] at hx
    have hr : (∑ i ∈ univ.erase q, algebraMap ℚ[X] Fr (monF i) • constQ ρ (H (rowAt x i))) ∈ W :=
      Submodule.sum_mem _ fun i hi => W.smul_mem _ (ht i (by
        have hh := (mem_erase.mp hi).1
        have : i.val ≠ q.val := fun h => hh (Fin.ext h)
        omega))
    have hv := (W.add_mem_iff_right hr).mp hx
    change constQ ρ (H (rowAt x q)) ∈ W
    simpa [monF,hq] using hv
  · exact ht _ (Nat.pos_of_ne_zero hq)

theorem recover_pure (a : ι → ℕ) (k : ℕ) (Y : (Fin M × ι → ℚ) → Prop)
    (hy : ∀ y, Y y → ∀ l, Y (shifted a l y))
    (hw : ∀ y, Y y → extendP ρ (polyCol H y) ∈ W)
    (hx : Y x) (hp : ∀ i, a i ≠ k → ∀ q, x (q,i) = 0) :
    ∀ q, blockMap a k (rowAt x q) ∈ rationalPart H W := by
  have he (q : Fin M) : blockMap a k (rowAt x q) = rowAt x q := by
    ext i
    by_cases h : a i = k <;> simp [rowAt,blockMap,h]
    exact (hp _ h q).symm
  simp_rw [he]
  suffices ∀ n, ∀ y, Y y → (∀ i, a i ≠ k → ∀ q, y (q,i) = 0) →
      (∀ q : Fin M, n ≤ q.val → ∀ i, y (q,i) = 0) →
      ∀ q, rowAt y q ∈ rationalPart H W from this M x hx hp (by intros; omega)
  intro n
  induction n with
  | zero =>
    intro y _ _ h q
    have : rowAt y q = 0 := funext (h q (Nat.zero_le _))
    rw [this]; exact zero_mem _
  | succ n ih =>
    intro y h hy' ht
    have heq (q : Fin M) (i : ι) : shifted a k y (q,i) =
        if h : q.val+1 < M then y (⟨q.val+1,h⟩,i) else 0 := by
      by_cases hi : a i = k
      · simp [shifted,stepQ,hi]
      · simp [shifted,stepQ,hy' _ hi]
    have hs := ih _ (hy y h k) (fun i hi q => by simp [heq,hy' _ hi])
      (by intro q hq i; rw [heq]; split; exact ht _ (by simp; omega) _; rfl)
    apply recover_zero (hw _ h)
    intro q hq
    let p : Fin M := ⟨q.val-1,by omega⟩
    have he' : rowAt (shifted a k y) p = rowAt y q := by
      ext i
      have e : p.val+1 = q.val := by simp [p]; omega
      simp [rowAt,heq,e]
    rw [← he']
    exact hs p

end EBlocks
