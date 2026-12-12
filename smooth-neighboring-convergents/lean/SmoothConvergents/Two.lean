module

public import SmoothConvergents.Category

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Set


def TwoPrimes (p r s : ℕ) (c C : ℝ) (v P Q : ℕ) :=
  p^v < P ∧ P < 2*p^v ∧ p^v < Q ∧
  (∃ u w i j : ℕ, P = smooth r s u w ∧ Q = smooth r s i j) ∧
  c*√((p:ℝ)^v) ≤ log Q ∧ log Q ≤ C*√((p:ℝ)^v)

theorem two_primes (p r s : ℕ) (hp : Primes p r s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ G : Set ℝ, Dense G ∧ IsGδ G ∧
      ∀ x ∈ G, Irrational x ∧ (x ∈ Ioo (1:ℝ) 2 →
        ∀ N : ℕ, ∃ v ≥ N, ∃ P Q : ℕ, TwoPrimes p r s c C v P Q ∧ Transition x P (p^v) Q) := by
  obtain ⟨c,C,hc,hC,V,hV,hL,hH⟩ := scales p r s hp
  refine ⟨c,C,hc,hC,realization p hp.1 (TwoPrimes p r s c C) ?_⟩
  intro l h hl hlt h2 N
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hH l h hl.le hlt h2.le)
  obtain ⟨v,hv,hv'⟩ := hV.exists_gt (max m N)
  obtain ⟨u,w,i,j,hP,hP',hQ,hS,hb⟩ := hm v (by omega) hv
  have hq := pow_pos hp.1.pos v
  have hh : 0 < ((p^v:ℕ):ℝ) := by exact_mod_cast hq
  have hf : p^v < smooth r s u w := by
    exact_mod_cast (lt_mul_of_one_lt_left hh hl).trans hP
  have hg : smooth r s u w < 2*p^v := by
    exact_mod_cast hP'.trans (mul_lt_mul_of_pos_right h2 hh)
  have ha := hL v hv u w i j hf hg hS
  rw [Nat.cast_pow] at ha hb hP hP'
  exact ⟨v,by omega,_,_,⟨hf,hg,hQ,⟨u,w,i,j,rfl,rfl⟩,ha,hb⟩,hQ,hS,hP,hP'⟩

end SmoothConvergents
