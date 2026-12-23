module
public import EBlocks.Parameters
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Real
open scoped Classical

def third (K s : ℕ) := 2097152*K*s

def cost (K n s j k : ℕ) := cellSize n s * j + stepSize n s * (k+third K s)

variable {n K C s t j k : ℕ} {v : Word}

theorem long_prefix (hx : 96000 ≤ log (log n)) : 1000*mesh 800000 ≤ n := by
  have hn : 2 ≤ n := by
    by_contra! hl
    interval_cases n <;> norm_num at hx
  have hp : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  have l : 64 * (1 : ℝ) ≤ log n := by linarith [log_le_sub_one_of_pos hp]
  have he : (2 : ℝ)^64 ≤ n := by
    calc
      _ ≤ (exp 1)^64 := pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
      _ = exp (64 * 1) := by simp
      _ ≤ exp (log n) := exp_le_exp.mpr l
      _ = _ := exp_log (by positivity)
  have hl : 2^64 ≤ n := by exact_mod_cast he
  unfold mesh
  omega

theorem cost_bound (hs : 1 ≤ s) (hn : 1000*mesh s ≤ n)
    (hu : 1001 * (6291456*j+k+third K s) < t*(K*mesh s)) :
    1000 * cost K n s j k < t * (K*n) := by
  obtain ⟨ha,_,_,hi,_⟩ := grid_bounds hs hn K
  have he : mesh s * stepSize n s = s * cellSize n s := by
    unfold mesh cellSize
    ring
  rw [← he] at hi
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1001 : ℕ) by decide)
  calc
    _ = 1001 * (6291456*j+k+third K s) * stepSize n s * 1000 := by
          unfold cost cellSize; ring
    _ < t*(K*mesh s)*stepSize n s*1000 :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hu ha) (by decide)
    _ = t*K*(1000*(mesh s*stepSize n s)) := by ring
    _ ≤ t*K*(1001*n) := Nat.mul_le_mul_left _ hi
    _ = _ := by ring

/-- The first row uses K = 32 C, with integral K even for nonintegral C. -/
theorem first_grid (hk : 32 ≤ K) (hx : 3000*(K : ℝ) ≤ log (log n))
    (hq : 32 * blocks v (K*n) n ≤ K*n) :
    ∃ S w, Tiles (K*n) (cellSize n 136) S w ∧
      32 * types v S w ≤ 400*K ∧ S.card ≤ 140*K ∧
      rests S (stepSize n 136) ≤ 4*K ∧
      1000 * cost K n 136 (3*types v S w) (1000*rests S (stepSize n 136)) < 610*(K*n) := by
  have hl := long_prefix (n := n) (by
    have : (32 : ℝ) ≤ K := by exact_mod_cast hk
    linarith)
  have hn : 1000*mesh 136 ≤ n := le_trans (by decide) hl
  obtain ⟨S,w,ht,hd,hm,hp⟩ :=
    parameter_count (g := 2) (by decide) (by decide) hk (by decide) hn hq
  refine ⟨S,w,ht,by omega,by omega,by omega,cost_bound (by decide) hn ?_⟩
  unfold third mesh
  omega

theorem second_grid (hc : 1 ≤ C) (hx : 100000000*(C : ℝ) ≤ log (log n))
    (hq : blocks v (11*C*n) n ≤ C*n) :
    ∃ S w, Tiles (11*C*n) (cellSize n 800000) S w ∧
      types v S w ≤ 811900*C ∧ S.card ≤ 8805500*C ∧
      rests S (stepSize n 800000) ≤ 5500*C ∧
      1000 * cost (11*C) n 800000 (3*types v S w) (1000*rests S (stepSize n 800000)) <
        611*(11*C*n) := by
  have hn := long_prefix (n := n) (by
    have : (1 : ℝ) ≤ C := by exact_mod_cast hc
    linarith)
  have hq' : 11 * blocks v (11*C*n) n ≤ 11*C*n := by
    exact (Nat.mul_le_mul_left 11 hq).trans_eq (mul_assoc _ _ _).symm
  obtain ⟨S,w,ht,hd,hm,hp⟩ :=
    parameter_count (g := 250) (by decide) (by decide) (by omega) (by decide) hn hq'
  refine ⟨S,w,ht,by omega,by omega,by omega,cost_bound (by decide) hn ?_⟩
  unfold third mesh
  omega

theorem relation_grid (hc : 1 ≤ C) (hs : 1 ≤ s) (hn : 1000*mesh (800000*s) ≤ n)
    (hq : blocks v (15*s*C*n) n ≤ C*n) :
    ∃ S w, Tiles (15*s*C*n) (cellSize n (800000*s)) S w ∧
      types v S w ≤ 813900*s*C ∧ S.card ≤ 15*s*C*mesh (800000*s) ∧
      rests S (stepSize n (800000*s)) ≤ 500*(15*s*C) ∧
      1000 * cost (15*s*C) n (800000*s) (4*s*types v S w)
        (1000*s*rests S (stepSize n (800000*s))) < 606*(15*s*C*n) := by
  have hq' : 15*s * blocks v (15*s*C*n) n ≤ 15*s*C*n := by
    exact (Nat.mul_le_mul_left (15*s) hq).trans_eq (mul_assoc _ _ _).symm
  have hk : 15*s ≤ 15*s*C := Nat.le_mul_of_pos_right _ hc
  obtain ⟨S,w,ht,hd,hm,hp⟩ :=
    parameter_count (g := 250) (by decide) (by omega) hk (by omega) hn hq'
  have hsc : 0 < s*C := Nat.mul_pos hs hc
  have hssc : s*C ≤ s^2*C := by
    rw [pow_two,mul_assoc]; exact Nat.le_mul_of_pos_left _ hs
  have d : types v S w ≤ 813900*s*C := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 250*(15*s) by positivity)
    apply hd.trans
    apply le_of_eq
    ring
  refine ⟨S,w,ht,d,?_,by omega,cost_bound (by omega) hn ?_⟩
  · apply hm.trans
    unfold mesh
    ring_nf
    omega
  · have hd' := Nat.mul_le_mul_left s d
    have hp' := Nat.mul_le_mul_left s hp
    unfold third mesh
    ring_nf at hd' hp' ⊢
    omega

end EBlocks
