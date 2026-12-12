module

public import SmoothConvergents.Prices

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter


def Lower (q r s : ℕ) (c : ℝ) := ∀ u w i j : ℕ,
  q < smooth r s u w → smooth r s u w < 2*q →
  Signed q (smooth r s u w * smooth r s i j) 1 → c*√(q:ℝ) ≤ log (smooth r s i j)

def Upper (q r s : ℕ) (l h C : ℝ) :=
  ∃ u w i j : ℕ, l*q < smooth r s u w ∧ (smooth r s u w : ℝ) < h*q ∧
    q < smooth r s i j ∧ Signed q (smooth r s u w * smooth r s i j) 1 ∧
    log (smooth r s i j) ≤ C*√(q:ℝ)

theorem smooth_mul (r s u w i j : ℕ) :
    smooth r s u w * smooth r s i j = smooth r s (u+i) (w+j) := by
  simp only [smooth,pow_add];ring

def Window (p r s C v : ℕ) :=
  (∀ A B : ℕ, A+B ≠ 0 → Signed (p^v) (r^A*s^B) 1 → p^v ≤ (C*(A+B))^2*p) ∧
  ∀ u w : ℕ, ∃ i j : ℕ, (p^(v+1)).sqrt ≤ i ∧ i ≤ 5*(p^(v+1)).sqrt ∧
    (p^(v+1)).sqrt ≤ j ∧ j ≤ 5*(p^(v+1)).sqrt ∧ r^(u+i)*s^(w+j) ≡ 1 [MOD p^v]

theorem lower (p r s C : ℕ) (hp : Primes p r s) (hc : 0 < C) :
    ∀ᶠ v : ℕ in atTop, Window p r s C v → Lower (p^v) r s (low p r s C) := by
  filter_upwards [small_log p hp.1 _ (low_pos hp hc)] with v hv
  intro hw u w i j h₁ h₂ hs
  have hp' := hp.1.pos
  have hn : u+i+(w+j) ≠ 0 := by
    intro he
    rw [show u=0 by omega,show w=0 by omega] at h₁
    simp only [smooth,pow_zero,mul_one] at h₁
    exact (not_lt_of_ge (one_le_pow₀ (show 1 ≤ p from hp'))) h₁
  rw [smooth_mul] at hs
  have h := lower_price hp hc (u+i) (w+j) (hw.1 _ _ hn hs)
  rw [← smooth_mul, Nat.cast_mul,log_mul (smooth_pos hp.2.1 hp.2.2.1 _ _).ne'
    (smooth_pos hp.2.1 hp.2.2.1 _ _).ne'] at h
  have hi := log_lt_log (smooth_pos hp.2.1 hp.2.2.1 u w)
    (show (smooth r s u w:ℝ) < 2*(p:ℝ)^v by exact_mod_cast h₂)
  rw [Nat.cast_pow]
  linarith

theorem upper (p r s C : ℕ) (hp : Primes p r s) (l h : ℝ) (hl : 0 < l) (hlt : l < h) :
    ∀ᶠ v : ℕ in atTop, Window p r s C v → Upper (p^v) r s l h (high p r s) := by
  obtain ⟨M,hm⟩ := numerator r s hp.2.1 hp.2.2.1 hp.2.2.2.2.2 l h hl hlt
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.1.one_lt : 1 < (p:ℝ))
  filter_upwards [ht.eventually hm,small_log p hp.1 (log r/2) (half_pos (log_prime hp.2.1))]
    with v hv hlog
  intro hw
  obtain ⟨u,w,_,hu,hw'⟩ := hv
  obtain ⟨i,j,hi,hi',_,hj,hk⟩ := hw.2 u w
  refine ⟨u,w,i,j,by simpa using hu,by simpa using hw',large_product hp i j hi (by linarith),
    ?_,by rw [Nat.cast_pow];exact upper_price hp i j hi' hj⟩
  rw [smooth_mul]
  exact Or.inl ((ZMod.natCast_eq_natCast_iff ..).mpr hk)

/-- The simultaneous square-root scale in Theorem 1.1(ii), formulated
with the signed congruence for the next denominator. -/
theorem scales (p r s : ℕ) (hp : Primes p r s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ V : Set ℕ, V.Infinite ∧
      (∀ v ∈ V, Lower (p^v) r s c) ∧
      ∀ l h : ℝ, 1 ≤ l → l < h → h ≤ 2 →
        ∀ᶠ v : ℕ in atTop, v ∈ V → Upper (p^v) r s l h C := by
  obtain ⟨K,hK,hV⟩ := balanced p r s hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lower p r s K hp hK)
  refine ⟨low p r s K,high p r s,low_pos hp hK,high_pos hp,
    {v | N ≤ v ∧ Window p r s K v},?_,fun v hv ↦ hN _ hv.1 hv.2,?_⟩
  · apply Set.infinite_of_forall_exists_gt
    intro m
    obtain ⟨v,hv,hw⟩ := hV (max N (m+1))
    exact ⟨v,⟨by omega,hw⟩,by omega⟩
  intro l h hl hlt _
  filter_upwards [upper p r s K hp l h (by linarith) hlt] with v hv
  exact fun hm ↦ hv hm.2

end SmoothConvergents
