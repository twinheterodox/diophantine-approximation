module

public import MobiusDigits.Classes

@[expose] public section
noncomputable section
namespace MobiusDigits
open Filter Finset
open scoped Topology

variable {K : Type} [Field K] [CharZero K] {I : Type} {m M : ℕ}

def eligible (M : ℕ) {m : ℕ} (a : (ZMod m)ˣ) (n : ℕ) : Prop :=
  0 < n ∧ n.Coprime M ∧ (n:ZMod m) = a.val

theorem fresh [NeZero m] (hM : 0 < M) {a : (ZMod m)ˣ} {n : ℕ} (hn : eligible M a n)
    (j : ℕ) (hj : 0 < j) :
    ∃ p : ℕ, eligible M a (n*p^j) ∧ ∀ u, arith u (n*p^j) = arith u n * u j := by
  obtain ⟨p,hp,hpr,hpx⟩ := Nat.forall_exists_prime_gt_and_eq_mod (isUnit_one (M := ZMod m)) (n+M)
  have hpn := Nat.coprime_of_lt_prime hn.1.ne' (by omega) hpr
  have hpm := Nat.coprime_of_lt_prime hM.ne' (by omega) hpr
  exact ⟨p,⟨Nat.mul_pos hn.1 (pow_pos hpr.pos _),hn.2.1.mul_left (hpm.pow_left _),
    by rw [Nat.cast_mul,Nat.cast_pow,hpx,one_pow,mul_one,hn.2.2]⟩,
    fun u => append_prime u hn.1 hpr hpn hj⟩

/-- Subtract the relation multiplied by one competitor's prime-power
value from the same relation at an enlarged argument. -/
theorem eliminate [NeZero m] (hM : 0 < M) (a : (ZMod m)ˣ) (u : I → ℕ → ℤ)
    (t : I) (s : Finset I) (ht : t ∈ s) (hu : ∀ i ∈ s, i ≠ t → ∃ j > 0, u t j ≠ u i j)
    (c : I → K) (hc : c t ≠ 0)
    (he : ∀ n, eligible M a n → ∑ i ∈ s, c i * (arith (u i) n : K) = 0) :
    ∀ n, eligible M a n → arith (u t) n = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases hx : ∃ i ∈ s, i ≠ t
    · obtain ⟨l,hl,hlt⟩ := hx
      obtain ⟨j,hj,hne⟩ := hu l hl hlt
      let b (i : I) := c i * ((u i j:K) - (u l j:K))
      refine ih (s.erase l) (erase_ssubset hl) (mem_erase.mpr ⟨hlt.symm,ht⟩)
        (fun i hi => hu i (mem_of_mem_erase hi)) b
        (mul_ne_zero hc (sub_ne_zero.mpr (by exact_mod_cast hne))) ?_
      intro n hn
      obtain ⟨p,hp,h⟩ := fresh hM hn j hj
      rw [sum_erase_eq_sub hl, show b l = 0 by simp [b],zero_mul,sub_zero]
      calc
        _ = (∑ i ∈ s, c i * (arith (u i) (n*p^j):K)) -
            (u l j:K) * ∑ i ∈ s, c i * (arith (u i) n:K) := by
          rw [mul_sum,← sum_sub_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [h,Int.cast_mul]
          unfold b
          ring
        _ = 0 := by rw [he _ hp,he _ hn];ring
    · intro n hn
      have h : s = {t} := by ext i;simpa using
        (show i ∈ s ↔ i = t from ⟨fun hi => Classical.byContradiction fun h => hx ⟨i,hi,h⟩,fun he => he ▸ ht⟩)
      have H := he n hn
      rw [h,sum_singleton] at H
      exact Int.cast_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hc)

end MobiusDigits
