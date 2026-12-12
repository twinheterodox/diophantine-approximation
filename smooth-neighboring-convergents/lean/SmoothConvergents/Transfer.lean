module

public import SmoothConvergents.Divisor

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset


def SystemOfPrimes (p : ℕ) (F : Finset ℕ) :=
  p.Prime ∧ 1 < F.card ∧ ∀ r ∈ F, Nat.Prime r ∧ p ≠ r

theorem has_minimum (p : ℕ) (F : Finset ℕ) (hp : SystemOfPrimes p F) (v : ℕ) :
    ∃ n, Minimum F (p^v) n := by
  obtain ⟨r,hr,_⟩ := exists_mem_ne hp.2.1 p
  obtain ⟨hr',hn⟩ := hp.2.2 r hr
  have hb := Nat.totient_pos.mpr (pow_pos hp.1.pos v)
  have hc := ((Nat.coprime_primes hp.1 hr').mpr hn).symm.pow_right v
  have he : ∃ n, Eligible F (p^v) n := ⟨_,one_lt_pow₀ hr'.one_lt hb.ne',
    (base_supported hr' hr).pow _,Or.inl ((ZMod.natCast_eq_natCast_iff ..).mpr
      (Nat.ModEq.pow_totient hc))⟩
  classical
  exact ⟨Nat.find he,Nat.find_spec he,fun _ h ↦ Nat.find_min' he h⟩

theorem uniform (F : Finset ℕ) (p : ℕ) (hp : SystemOfPrimes p F)
    (l h : ℝ) (hl : 1 ≤ l) (hlt : l < h) (hh : h ≤ 2) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ v : ℕ in atTop,
      ∀ n, Eligible F (p^v) n → Realizes F (p^v) (n^K) l h := by
  have hb : ∀ᶠ K : ℕ in atTop, ∀ r ∈ F, ∀ s ∈ F,
      ∀ᶠ v : ℕ in atTop, r ≠ s → ∀ n, Enough F (p^v) n r s →
        Realizes F (p^v) (n^K) l h := by
    refine (eventually_all_finite F.finite_toSet).mpr fun r hr ↦ ?_
    refine (eventually_all_finite F.finite_toSet).mpr fun s hs ↦ ?_
    by_cases hr' : r = s
    · exact Eventually.of_forall fun K ↦ Eventually.of_forall fun v hn ↦ (hn hr').elim
    have ht : Primes p r s :=
      ⟨hp.1,(hp.2.2 _ hr).1,(hp.2.2 _ hs).1,(hp.2.2 _ hr).2,(hp.2.2 _ hs).2,hr'⟩
    filter_upwards [fixed_pair F p r s ht hr hs l h hl hlt hh] with K hk
    filter_upwards [hk] with v hv
    exact fun _ ↦ hv
  filter_upwards [hb] with K hk
  have hu : ∀ᶠ v : ℕ in atTop, ∀ r ∈ F, ∀ s ∈ F, r ≠ s →
      ∀ n, Enough F (p^v) n r s → Realizes F (p^v) (n^K) l h := by
    exact (eventually_all_finite F.finite_toSet).mpr (fun r hr ↦
      (eventually_all_finite F.finite_toSet).mpr (hk r hr))
  filter_upwards [hu] with v hv
  intro n hn
  obtain ⟨r,hr,s,hs,hne,h⟩ := dominant hn hp.2.1
  exact hv r hr s hs hne n ⟨hn,h⟩

/-- A power comparison is equivalent to a constant-factor bound
for logarithms. The exponent 3 in the lower comparison absorbs 2. -/
theorem transfer (F : Finset ℕ) (p : ℕ) (hp : SystemOfPrimes p F)
    (l h : ℝ) (hl : 1 ≤ l) (hlt : l < h) (hh : h ≤ 2) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ v : ℕ in atTop, ∀ n, Minimum F (p^v) n →
      Realizes F (p^v) (n^K) l h ∧
      ∀ P Q : ℕ, Supported F P → Supported F Q → p^v < P → P < 2*p^v →
        p^v < Q → Signed (p^v) (P*Q) 1 → n ≤ Q^3 := by
  obtain ⟨K,hK,h⟩ := ((eventually_gt_atTop 0).and (uniform F p hp l h hl hlt hh)).exists
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with v hv
  intro n hn
  refine ⟨hv n hn.1,?_⟩
  intro P Q hP hQ h₁ h₂ h₃ hs
  have hq := pow_pos hp.1.pos v
  have hpq : 1 < P*Q := by nlinarith
  apply (hn.2 (P*Q) ⟨hpq,hP.mul hQ,hs⟩).trans
  rw [pow_succ Q 2]
  exact Nat.mul_le_mul_right _ (by nlinarith)

end SmoothConvergents
