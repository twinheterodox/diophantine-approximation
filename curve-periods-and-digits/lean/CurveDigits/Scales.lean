module
public import CurveDigits.Assemble
public import CurveDigits.Boxes
@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter
open scoped Classical

theorem chooseScale {ι : Type} [Fintype ι] (u v : ι → Word) (C M N : ℕ)
    (hM : 2^(4*(N+2)) ≤ M)
    (he : ∀ i, ((errors (u i) (v i) 0 M).card : ℝ) ≤ C * Real.log M) :
    ∃ n, N+2 ≤ n ∧ (N+2)*n ≤ M ∧ ∀ i L, L*n ≤ M →
      (errors (u i) (v i) n (L*n)).card ≤ (8*(Fintype.card ι*C)+1)*L := by
  let k := Nat.log 2 M / 4
  have hk : N+2 ≤ k := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hM
    unfold k
    omega
  have hp : 0 < M := lt_of_lt_of_le (by positivity) hM
  have lg : Real.log M ≤ ((4*k+4 : ℕ) : ℝ) := by
    have up : M < 2^(4*k+4) := (Nat.log_lt_iff_lt_pow (by decide) hp.ne').mp (by unfold k; omega)
    have h := Real.log_le_log (by positivity : 0 < (M : ℝ))
      (by exact_mod_cast up.le : (M : ℝ) ≤ 2^(4*k+4))
    rw [Real.log_pow] at h
    exact h.trans (mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]))
  let d (i : ι) (p q : ℕ) := (errors (u i) (v i) p q).card
  have mono (i : ι) (p : ℕ) {a b : ℕ} (h : a ≤ b) : d i p a ≤ d i p b :=
    card_le_card (filter_subset_filter _ (Ico_subset_Ico le_rfl h))
  let D (j : ℕ) := ∑ i, d i 0 (min M (2^j))
  have bd (j) : D j ≤ Fintype.card ι*C*(4*k+4) := by
    calc
      _ ≤ ∑ _i : ι, C*(4*k+4) := sum_le_sum (fun i _ => by
        apply (mono i 0 (min_le_left ..)).trans
        exact_mod_cast (he i).trans (mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg C)))
      _ = _ := by simp [mul_assoc]
  obtain ⟨j,lo,hi,bound⟩ := select_scale D _ k bd (by omega)
  let n := 2^j
  have hn : N+2 ≤ n := le_trans (by omega : N+2 ≤ j) Nat.lt_two_pow_self.le
  have big : (N+2)*n ≤ M := calc
    _ ≤ 2^(N+2)*2^j := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ ≤ 2^(Nat.log 2 M) := by
      rw [← pow_add]
      have : 4*k ≤ Nat.log 2 M := by unfold k; omega
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_log_le_self 2 hp.ne'
  have nm : n ≤ M := (Nat.le_mul_of_pos_left n (by omega : 0 < N+2)).trans big
  refine ⟨n,hn,big, fun i L hL => ?_⟩
  let m := min M (2^(j+L))
  have nm' : n ≤ m := le_min nm (Nat.pow_le_pow_right (by decide) (by omega : j ≤ j+L))
  have lm : L*n ≤ m := le_min hL (by
    rw [add_comm j,pow_add]
    exact Nat.mul_le_mul_right n Nat.lt_two_pow_self.le)
  have split (a : ι) : d a 0 m = d a 0 n + d a n m := by
    unfold d errors
    rw [← Ico_union_Ico_eq_Ico (Nat.zero_le n) nm',filter_union,
      card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive ..))]
  have le := bound L
  change (∑ a, d a 0 m) ≤ (∑ a, d a 0 (min M n)) + _ at le
  simp_rw [split, sum_add_distrib, min_eq_right nm] at le
  exact (mono i n lm).trans ((single_le_sum (f := fun a => d a n m)
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_of_add_le_add_left le))
end CurveDigits
