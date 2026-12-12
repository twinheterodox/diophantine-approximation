module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Int


/-- Consecutive rational values in the ordinary continued fraction. -/
def Next (x : ℝ) (a b : ℚ) :=
  ∃ n : ℕ, x.convergent n = a ∧ x.convergent (n+1) = b

theorem prepend (a : ℤ) (x : ℝ) (h : 1 < x) (n : ℕ) :
    ((a:ℝ)+x⁻¹).convergent (n+1) = a+(x.convergent n)⁻¹ := by
  have hl : ⌊(a:ℝ)+x⁻¹⌋ = a := by
    rw [floor_eq_iff]
    exact ⟨le_add_of_nonneg_right (inv_nonneg.mpr (by linarith)),
      by linarith [inv_lt_one_of_one_lt₀ h]⟩
  rw [convergent_succ,Int.fract,hl,add_sub_cancel_left,inv_inv]

theorem Next.shift (a : ℤ) {x : ℝ} (h : 1 < x) {u v : ℚ} (hn : Next x u v) :
    Next (a+x⁻¹) (a+u⁻¹) (a+v⁻¹) := by
  obtain ⟨n,hu,hv⟩ := hn
  exact ⟨n+1,by rw [prepend a x h,hu],by rw [prepend a x h,hv]⟩

theorem start (a b : ℤ) (hb : 1 ≤ b) (t : ℝ) (ht : 1 < t) :
    Next (a+((b:ℝ)+t⁻¹)⁻¹) a (a+(b:ℚ)⁻¹) := by
  have ht' : 0 < t := by linarith
  have h : 1 < (b:ℝ)+t⁻¹ := by
    have : (1:ℝ) ≤ b := by exact_mod_cast hb
    linarith [inv_pos.mpr ht']
  refine ⟨0,?_,?_⟩
  · rw [convergent_zero,Int.cast_inj,Int.floor_eq_iff]
    have : 0 < (b:ℝ)+t⁻¹ := by linarith
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith [inv_lt_one_of_one_lt₀ h]⟩
  rw [prepend _ _ h,convergent_zero,Int.floor_eq_iff.mpr
    (show (b:ℝ) ≤ b+t⁻¹ ∧ (b:ℝ)+t⁻¹ < b+1 from
      ⟨le_add_of_nonneg_right (by positivity),by linarith [inv_lt_one_of_one_lt₀ ht]⟩)]

def point (P q R Q : ℤ) (t : ℝ) := (R*t+P)/(Q*t+q)

theorem first_step (P R Q : ℤ) (t : ℝ) (ht : 1 < t) (hq : 1 ≤ Q)
    (h : R = P*Q+1 ∨ (P*Q=R+1 ∧ 1 < Q)) :
    Next (point P 1 R Q t) P (R/Q) := by
  have ht' : 0 < t := by linarith
  have hq' : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hq'' : 0 < (Q:ℚ) := by exact_mod_cast (show 0 < Q by omega)
  rcases h with rfl|⟨he,hl⟩
  · convert start P Q hq t ht using 1
    · unfold point;push_cast;field_simp;ring
    · push_cast;field_simp
  have hh : 1 < (Q:ℝ)-1+t⁻¹ := by
    have : (2:ℝ) ≤ Q := by exact_mod_cast (show 2 ≤ Q by omega)
    linarith [inv_pos.mpr ht']
  have hk : 1 < ((1:ℤ):ℝ)+(((Q-1:ℤ):ℝ)+t⁻¹)⁻¹ := by
    push_cast
    have : 0 < (Q:ℝ)-1+t⁻¹ := by linarith
    exact lt_add_of_pos_right _ (by positivity)
  have hv : R = P*Q-1 := by omega
  rw [hv]
  convert Next.shift (P-1) hk (start 1 (Q-1) (by omega) t ht) using 1
  · unfold point;push_cast
    have hh' : 0 < (Q:ℝ)-1 := by exact_mod_cast (show 0 < Q-1 by omega)
    field_simp;ring
  · push_cast;ring
  · have : 0 < (Q:ℚ)-1 := by exact_mod_cast (show 0 < Q-1 by omega)
    push_cast;field_simp;ring

end SmoothConvergents
