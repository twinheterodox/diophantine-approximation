module
public import EBlocks.Hull
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} {M : ℕ}

def nextC (a : ι → ℕ) (x : Fin M × ι → ℤ) (p : Fin M × ι) : ℤ :=
  (if h : p.1.val + 1 < M then x (⟨p.1.val+1,h⟩,p.2) else 0) - a p.2 * x p

theorem choose_next (l q : ℕ) (z : ℤ) :
    ((l+1).choose q:ℤ) * z^(l+1-q) =
      (l.choose q:ℤ) * z^(l-q) * z +
      (if q = 0 then 0 else (l.choose (q-1):ℤ) * z^(l-(q-1))) := by
  cases q with
  | zero => simp [pow_succ]
  | succ q =>
    simp only [Nat.choose_succ_succ,Nat.succ_sub_succ_eq_sub,Nat.cast_add,Nat.succ_ne_zero,
      ite_false,Nat.sub_zero]
    by_cases h : q+1 ≤ l
    · have hp : z^(l-q) = z^(l-(q+1))*z := by rw [← pow_succ]; congr 1; omega
      simp only [hp,Nat.succ_eq_add_one]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : l < q.succ)]
      simp

theorem jet_next (a : ι → ℕ) (x : Fin M × ι → ℤ) (l : ℕ) (j : ι) :
    jetZ a l (nextC a x) j = jetZ a (l+1) x j := by
  let f (q : Fin (M+1)) : ℤ := if h : q.val < M then
    (if q.val = 0 then 0 else (l.choose (q.val-1):ℤ) * (-(a j:ℤ))^(l-(q.val-1))) *
      x (⟨q.val,h⟩,j) else 0
  have he : ∑ q : Fin M, f q.succ = ∑ q : Fin M, f q.castSucc := by
    have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
    have h0 : f 0 = 0 := by simp [f]
    have ht : f (Fin.last M) = 0 := by simp [f]
    rwa [h0,ht,zero_add,add_zero] at h
  unfold jetZ
  simp_rw [choose_next,add_mul]
  rw [sum_add_distrib]
  have hk : ∀ q : Fin M, f q.castSucc =
      (if q.val = 0 then 0 else (l.choose (q.val-1):ℤ) * (-(a j:ℤ))^(l-(q.val-1))) * x (q,j) :=
    fun q => by simp only [f,Fin.val_castSucc,q.isLt,dite_true,Fin.eta]
  simp_rw [← hk]
  rw [← he,← sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [f,nextC]
  split <;> ring

end EBlocks
