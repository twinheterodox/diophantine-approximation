module

public import SmoothConvergents.Changes

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset


def Rich (F : Finset ℕ) (n D : ℕ) :=
  ∃ r ∈ F, ∃ s ∈ F, r ≠ s ∧ ∃ a : ℕ, r^a ∣ n ∧ n ≤ (r^a)^F.card ∧ s^D ∣ n

def cap (F : Finset ℕ) (D : ℕ) := (∏ s ∈ F, s)^D

theorem thin {F : Finset ℕ} {q n D : ℕ} (hf : 1 < F.card) (hf' : ∀ t ∈ F, 0 < t)
    (h : Eligible F q n) (hn : ¬ Rich F n D) :
    ∃ r ∈ F, ∃ z ≤ cap F D, ∃ a : ℕ, n = r^a*z := by
  obtain ⟨r,hr,s,hs,hne,a,ha,hh,_⟩ := dominant h hf
  let g := fun t ↦ t^n.factorization t
  have hpos := h.1
  have hd := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
  let S := n.primeFactors.erase r
  have hsub : S ⊆ F := fun t ht ↦ h.2.1 t (Nat.prime_of_mem_primeFactors (mem_erase.mp ht).2)
    (Nat.dvd_of_mem_primeFactors (mem_erase.mp ht).2)
  have hb : (∏ t ∈ S, g t) ∣ cap F D := by
    unfold cap
    rw [← prod_pow]
    refine dvd_trans (prod_dvd_prod_of_dvd g (fun t ↦ t^D) ?_) (prod_dvd_prod_of_subset S F (fun t ↦ t^D) hsub)
    intro t ht
    apply Nat.pow_dvd_pow
    by_contra! hbad
    exact hn ⟨r,hr,t,hsub ht,(mem_erase.mp ht).1.symm,a,ha,hh,
      (Nat.pow_dvd_pow t hbad.le).trans (Nat.ordProj_dvd n t)⟩
  have hk : 0 < cap F D := by
    exact pow_pos (prod_pos hf') _
  refine ⟨r,hr,_,Nat.le_of_dvd hk hb,?_⟩
  by_cases hx : r ∈ n.primeFactors
  · exact ⟨n.factorization r,hd.trans (mul_prod_erase _ g hx).symm⟩
  exact ⟨0,by rw [pow_zero,one_mul];simpa [S,erase_eq_of_notMem hx,g] using hd⟩

end SmoothConvergents
