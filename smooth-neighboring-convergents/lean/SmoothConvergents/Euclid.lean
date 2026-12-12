module

public import SmoothConvergents.Cylinder

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real


def Neighbors (P q R Q : ℤ) :=
  q ≤ Q ∧ (R*q=P*Q+1 ∨ (P*Q=R*q+1 ∧ q < Q))

theorem reduce_step (P q R Q : ℤ) (hq : 1 < q) (h : Neighbors P q R Q) :
    ∃ a p S : ℤ, P = a*q+p ∧ R = a*Q+S ∧ 0 < p ∧ p < q ∧ S ≤ Q ∧ Neighbors q p Q S := by
  let a := P/q
  let p := P%q
  let S := R-a*Q
  have he : P = a*q+p := by unfold a p;rw [mul_comm,add_comm,Int.emod_add_mul_ediv]
  have he' : R = a*Q+S := by unfold S;ring
  have hp := Int.emod_nonneg P (by omega : q ≠ 0)
  have hp' : p < q := Int.emod_lt_of_pos P (by omega)
  have hn : S*q=p*Q+1 ∨ p*Q=S*q+1 := by
    rcases h.2 with h|⟨h,_⟩
    · left; linear_combination h + Q*he - q*he'
    right; linear_combination h - Q*he + q*he'
  have hk := h.1
  have h₁ : 0 < p := by
    by_contra! hl
    have hp0 : p=0 := by unfold p at *;omega
    rw [hp0,zero_mul] at hn
    rcases le_or_gt S 0 with hS|hS
    · by_cases hz : S = 0
      · rw [hz,zero_mul] at hn;omega
      have := mul_le_mul_of_nonneg_right (by omega : S ≤ -1) (by omega : 0 ≤ q)
      rcases hn with h|h <;>linarith
    have := mul_le_mul_of_nonneg_right (by omega : 1 ≤ S) (by omega : 0 ≤ q)
    rcases hn with h|h <;>linarith
  have h₂ : p ≤ S := by
    by_contra! hn'
    have hu := mul_le_mul_of_nonneg_right (by omega : S ≤ p-1) (by omega : 0 ≤ q)
    have := mul_le_mul_of_nonneg_left hk h₁.le
    rcases hn with h|h <;> linarith
  have h₃ : S ≤ Q := by
    have hu := mul_le_mul_of_nonneg_right (by omega : p ≤ q-1) (by omega : 0 ≤ Q)
    by_contra! hl
    have := mul_le_mul_of_nonneg_right hl.le (by omega : 0 ≤ q)
    rcases hn with h|h <;> linarith
  refine ⟨a,p,S,he,he',h₁,hp',h₃,h₂,?_⟩
  rcases hn with h|h
  · right
    have := mul_le_mul_of_nonneg_left hk h₁.le
    refine ⟨by linarith,lt_of_le_of_ne h₂ ?_⟩
    intro heq;rw [← heq] at h;linarith
  left;linarith

theorem cylinder (P q R Q : ℤ) (hq : 0 < q) (h : Neighbors P q R Q)
    (t : ℝ) (ht : 1 < t) : Next (point P q R Q t) (P/q) (R/Q) := by
  by_cases hq' : q = 1
  · subst q
    simpa using first_step P R Q t ht h.1 (by simpa using h.2)
  obtain ⟨a,p,S,he,he',hp,hl,hu,hk⟩ := reduce_step P q R Q (by omega) h
  have hs := hp.trans_le hk.1
  have ht' : 0 < t := by linarith
  have qpos : 0 < (q:ℝ) := by exact_mod_cast hq
  have ppos : 0 < (p:ℝ) := by exact_mod_cast hp
  have spos : 0 < (S:ℝ) := by exact_mod_cast hs
  have Qpos : 0 < (Q:ℝ) := by exact_mod_cast (hq.trans_le h.1)
  have H : 1 < point q p Q S t := by
    rw [point,lt_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hu : (S:ℝ) ≤ Q) ht'.le,
      show (p:ℝ)<q by exact_mod_cast hl]
  have rec' := cylinder q p Q S hp hk t ht
  rw [he,he']
  convert Next.shift a H rec' using 1
  · unfold point;push_cast;rw [inv_div];field_simp;ring
  · push_cast;rw [inv_div];field_simp
  · have := hq.trans_le h.1
    push_cast;rw [inv_div];field_simp
termination_by q.toNat
decreasing_by omega

end SmoothConvergents
