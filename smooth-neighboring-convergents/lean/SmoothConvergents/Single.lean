module

public import SmoothConvergents.Linear

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Set


def OnePrime (p r : ℕ) (v P Q : ℕ) :=
  p^v < P ∧ P < 2*p^v ∧ p^v < Q ∧
  (∃ u j : ℕ, P = r^u ∧ Q = r^j) ∧
  rate p r * (p:ℝ)^v ≤ log Q ∧ log Q ≤ log r * (p:ℝ)^v

theorem one_supply (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hn : p ≠ r) :
    Supply p (OnePrime p r) := by
  intro l h hl hlt h2 N
  obtain ⟨m,hm⟩ := eventually_atTop.mp (tiny p hp _ (rate_pos hp hr))
  obtain ⟨v,hv,u,h₁,h₂⟩ := powers p r hp hr hn l h hl hlt (max N m)
  have hp' := hp.pos
  have hr' := hr.pos
  have hq : 0 < (p:ℝ)^v := by positivity
  have hP := (lt_mul_of_one_lt_left hq hl).trans h₁
  have hP' := h₂.trans (mul_lt_mul_of_pos_right h2 hq)
  let b := (p^v).totient
  have hb : 0 < b := Nat.totient_pos.mpr (pow_pos hp' _)
  have hc := ((Nat.coprime_primes hp hr).mpr hn).symm.pow_right v
  have hs : Signed (p^v) (r^b) 1 := Or.inl ((ZMod.natCast_eq_natCast_iff ..).mpr
    (Nat.ModEq.pow_totient hc))
  have hh := linear_price p r hp hr hn v b hb hs
  have ht := (log_lt_log (by positivity) hP').trans (hm v (by omega))
  rw [log_pow] at ht
  have he : u < b := by
    have hu := log_prime hr
    have hh' : (u:ℝ)*log r < b*log r := by linarith [mul_pos (rate_pos hp hr) hq]
    exact_mod_cast (lt_of_mul_lt_mul_right hh' hu.le)
  have hj : ((b-u:ℕ):ℝ)*log r ≥ rate p r * (p:ℝ)^v := by
    rw [Nat.cast_sub he.le];linarith
  have hu : log ((p:ℝ)^v) < ((b-u:ℕ):ℝ)*log r :=
    ((log_lt_log hq (by linarith : (p:ℝ)^v < 2*(p:ℝ)^v)).trans (hm v (by omega))).trans_le hj
  rw [← log_pow] at hu
  have hQ : p^v < r^(b-u) := by
    exact_mod_cast (log_lt_log_iff hq (by positivity)).mp hu
  refine ⟨v,by omega,r^u,r^(b-u),⟨by exact_mod_cast hP,by exact_mod_cast hP',hQ,
    ⟨u,b-u,rfl,rfl⟩,by rw [Nat.cast_pow,log_pow];exact hj,?_⟩,hQ,?_,
    by rw [Nat.cast_pow];exact h₁,by rw [Nat.cast_pow];exact h₂⟩
  · rw [Nat.cast_pow,log_pow,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show b-u ≤ p^v from (Nat.sub_le ..).trans (Nat.totient_le _)))
      (log_prime hr).le
  rw [← pow_add,Nat.add_sub_of_le he.le]
  exact hs

theorem one_prime (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hn : p ≠ r) :
    ∃ G : Set ℝ, Dense G ∧ IsGδ G ∧ ∀ x ∈ G, Irrational x ∧
      (x ∈ Ioo (1:ℝ) 2 → ∀ N : ℕ, ∃ v ≥ N, ∃ P Q : ℕ,
        OnePrime p r v P Q ∧ Transition x P (p^v) Q) :=
  realization p hp _ (one_supply p r hp hr hn)

end SmoothConvergents
