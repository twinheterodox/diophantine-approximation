module
public import CurveDigits.Imports
@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter

/-- A polynomial size box suffices even if some shifts coincide. -/
theorem boxes {G : Type} [AddCommGroup G] (T : Finset G) :
    ∃ H J : Finset G, H.Nonempty ∧ J.card ≤ 2 * H.card ∧
      ∀ a ∈ H, ∀ g ∈ T, a + g ∈ J := by
  classical
  let B (n : ℕ) := univ.image (fun f : T → Fin (n+1) => ∑ g : T, (f g).val • g.val)
  have hB (n : ℕ) : (B n).Nonempty :=
    ⟨_, mem_image_of_mem _ (mem_univ (fun _ => (0 : Fin (n+1))))⟩
  have small : ∃ n, (B (n+1)).card ≤ 2 * (B n).card := by
    by_contra! h
    have growth (n : ℕ) : 2^n ≤ (B n).card := by
      induction n with
      | zero => simpa using card_pos.mpr (hB 0)
      | succ n ih => rw [pow_succ]; specialize h n; omega
    obtain ⟨n, hn⟩ := ((tendsto_pow_const_div_const_pow_of_one_lt T.card
      (show (1 : ℝ) < 2 by norm_num)).comp (tendsto_add_atTop_nat 1)
        |>.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))).exists
    have hd : ((n+1 : ℕ) : ℝ)^T.card / 2^(n+1) < 1/2 := hn
    rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul, pow_succ] at hd
    have hn' : (n+1)^T.card < 2^n := by
      exact_mod_cast (lt_of_mul_lt_mul_right hd (by norm_num : (0 : ℝ) ≤ 2))
    have hbound : (B n).card ≤ (n+1)^T.card := by
      simpa only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        using (card_image_le (s := univ) (f := fun f : T → Fin (n+1) =>
          ∑ g : T, (f g).val • g.val))
    exact (not_lt_of_ge (le_trans (growth n) hbound)) hn'
  obtain ⟨n, hn⟩ := small
  refine ⟨B n, B (n+1), hB n, hn, ?_⟩
  intro a ha g hg
  obtain ⟨f, _, rfl⟩ := mem_image.mp ha
  let j : T := ⟨g, hg⟩
  let u : T → Fin (n+1+1) := fun i => ⟨(f i).val + if i = j then 1 else 0, by
    have := (f i).isLt
    split <;> omega⟩
  refine mem_image.mpr ⟨u, mem_univ _, ?_⟩
  simp [u, add_smul, ite_smul, sum_add_distrib, j]

/-- If D counts the combined errors before position 2^j, maximize the
surplus over a fixed slope. The maximizing index works at every horizon. -/
theorem select_scale (D : ℕ → ℕ) (B k : ℕ)
    (bound : ∀ i, D i ≤ B * (4*k+4)) (hk : 1 ≤ k) :
    ∃ j, k ≤ j ∧ j ≤ 2*k ∧ ∀ t, D (j+t) ≤ D j + (8*B+1)*t := by
  let p (i : ℕ) := (D i : ℤ) - ((8*B+1 : ℕ) : ℤ) * i
  obtain ⟨j, hj, hmax⟩ := exists_max_image (Icc k (2*k)) p
    ⟨k, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨lo, hi⟩ := mem_Icc.mp hj
  have comp (i : ℕ) (h : k ≤ i) : p i ≤ p j := by
    by_cases h' : i ≤ 2*k
    · exact hmax i (mem_Icc.mpr ⟨h,h'⟩)
    refine le_trans ?_ (hmax k (mem_Icc.mpr ⟨le_rfl, by omega⟩))
    have hn : D i + (8*B+1)*k ≤ D k + (8*B+1)*i := by
      have h1 := Nat.mul_le_mul_left B (show 4*k+4 ≤ 8*k by omega)
      have h2 := Nat.mul_le_mul_left (8*B+1) (show 2*k ≤ i by omega)
      nlinarith [bound i]
    unfold p
    have ha : (D i : ℤ) + ((8*B+1 : ℕ) : ℤ)*k ≤ D k + ((8*B+1 : ℕ) : ℤ)*i := by exact_mod_cast hn
    linarith
  refine ⟨j,lo,hi, fun t => ?_⟩
  have := comp (j+t) (by omega)
  unfold p at this
  rw [Nat.cast_add j t, mul_add] at this
  exact_mod_cast (show (D (j+t) : ℤ) ≤ D j + ((8*B+1 : ℕ) : ℤ)*t by linarith)
end CurveDigits
