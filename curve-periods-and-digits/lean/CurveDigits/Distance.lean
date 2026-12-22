module
public import CurveDigits.Lift
@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter IntermediateField CurveDigits.Frame
open scoped Classical

def minEdits (b : ℕ) (x C : ℝ) (M : ℕ) : ℕ :=
  sInf {d | ∃ v, Simple b C M v ∧ (errors (digit b x) v 0 M).card = d}

theorem attained {b : ℕ} {C : ℝ} (hb : 2 ≤ b) (hC : 1 ≤ C) (x : ℝ) (M : ℕ) :
    ∃ v, Simple b C M v ∧ (errors (digit b x) v 0 M).card = minEdits b x C M := by
  apply Nat.sInf_mem (s := {d | ∃ v, Simple b C M v ∧ (errors (digit b x) v 0 M).card = d})
  refine ⟨_,fun _ => 0,⟨fun _ => by change 0 < b; omega,fun n hn _ => ?_⟩,rfl⟩
  have bound {α : Type} (c : α) : blocks (fun _ => c) M n ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨_,_,rfl⟩ := mem_image.mp ha
    obtain ⟨_,_,rfl⟩ := mem_image.mp hb
    rfl
  have le := bound (0 : ℕ)
  exact (show (blocks (fun _ => (0 : ℕ)) M n : ℝ) ≤ 1 by exact_mod_cast le).trans
    (one_le_mul_of_one_le_of_one_le hC (by exact_mod_cast hn))

variable {F : Periods} {b : ℕ} {x C : ℝ}

theorem singleton_mem (x : ℝ) : (x : ℂ) ∈ adjoin ℚ (family (fun _ : Unit => x)) :=
  subset_adjoin _ _ ⟨(), rfl⟩

theorem read_length (ar : Arithmetic F) (fac : Factors) (h : ContainsAlgebraics F)
    (hb : 2 ≤ b) (hi : Irrational x) (alg : IsAlgebraic F (x : ℂ)) (hC : 1 ≤ C) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ᶠ n : ℕ in atTop, C*n < (blocks (digit b x) (L*n) n : ℝ) := by
  by_contra fail
  obtain ⟨D,hD⟩ := exists_nat_gt C
  have hp : 1 ≤ D := by exact_mod_cast hC.trans hD.le
  have good : CommonBlocks (fun _ : Unit => b) (fun _ => x) := by
    refine ⟨D,hp,fun N => ?_⟩
    have bad : ∃ n : ℕ, N ≤ n ∧ (blocks (digit b x) ((N+1)*n) n : ℝ) ≤ C*n := by
      by_contra! no
      exact fail ⟨N+1,by omega,eventually_atTop.mpr ⟨N,no⟩⟩
    obtain ⟨n,hn,e⟩ := bad
    refine ⟨n,(N+1)*n,hn,Nat.mul_le_mul_right _ (by omega),fun _ => ?_⟩
    exact_mod_cast e.trans (mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg n))
  exact overPeriods h (finite_blocks ar fac _ _ (fun _ => hb) good) (singleton_mem x) hi alg

theorem distance_diverges (ar : Arithmetic F) (fac : Factors) (h : ContainsAlgebraics F)
    (hb : 2 ≤ b) (hi : Irrational x) (alg : IsAlgebraic F (x : ℂ)) (hC : 1 ≤ C) :
    Tendsto (fun M : ℕ => (minEdits b x C M : ℝ) / Real.log M) atTop atTop := by
  apply tendsto_atTop.2
  intro A
  by_contra fail
  obtain ⟨D,hD⟩ := exists_nat_gt (max A C)
  obtain ⟨ha,hc⟩ := max_lt_iff.mp hD
  have hp : 1 ≤ D := by exact_mod_cast hC.trans hc.le
  have good : CommonEdits (fun _ : Unit => b) (fun _ => x) := by
    refine ⟨D,hp,fun N => ?_⟩
    have bad : ∃ M : ℕ, N+2 ≤ M ∧ (minEdits b x C M : ℝ) / Real.log M < A := by
      by_contra! no
      exact fail (eventually_atTop.mpr ⟨N+2,no⟩)
    obtain ⟨M,hm,lt⟩ := bad
    have pos : 0 < Real.log M := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
    obtain ⟨v,⟨hv,hv'⟩,e⟩ := attained hb hC x M
    refine ⟨M,by omega,fun _ => ⟨v,⟨hv, fun n h1 h2 => (hv' n h1 h2).trans
      (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg n))⟩,?_⟩⟩
    rw [e]
    exact ((div_lt_iff₀ pos).mp (lt.trans ha)).le
  exact overPeriods h (finite_edits ar fac _ _ (fun _ => hb) good) (singleton_mem x) hi alg

theorem decimal_sqrt_pi (ar : Arithmetic F) (fac : Factors) (h : ContainsAlgebraics F)
    (hp : (Real.pi : ℂ) ∈ F) (hC : 1 ≤ C) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ᶠ n : ℕ in atTop,
      C*n < (blocks (digit 10 (Real.sqrt Real.pi)) (L*n) n : ℝ) := by
  apply read_length ar fac h (by decide) _ _ hC
  · apply Irrational.of_pow 2
    rw [Real.sq_sqrt Real.pi_pos.le]
    exact irrational_pi
  · apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
    exact isAlgebraic_algebraMap (A := ℂ) (⟨_,hp⟩ : F)
end CurveDigits
