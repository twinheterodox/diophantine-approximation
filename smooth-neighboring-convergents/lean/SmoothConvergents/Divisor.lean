module

public import SmoothConvergents.Support

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset


theorem expand (n q K : ℕ) (hq : 16 ≤ q) (hn : q ≤ n+1) (hk : 4 ≤ K) :
    2*q*q < n^K := by
  have hu : q ≤ 2*n := by omega
  have hh : 8 < n*n := by nlinarith
  calc
    2*q*q ≤ 2*(2*n)*(2*n) := by gcongr
    _ = 8*(n*n) := by ring
    _ < (n*n)*(n*n) := Nat.mul_lt_mul_of_pos_right hh (by omega)
    _ = n^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hk

theorem divisor (F : Finset ℕ) (q n P K : ℕ)
    (hn : Eligible F q n) (hd : P ∣ n) (hp' : 0 < P)
    (hbig : P*q < n) (hK : n ≤ K) :
    ∃ Q, Supported F Q ∧ q < Q ∧ Signed q (P*Q) 1 ∧ Q ≤ K ∧ P*Q = n := by
  obtain ⟨Q,rfl⟩ := hd
  exact ⟨Q,fun t ht h ↦ hn.2.1 t ht (dvd_mul_of_dvd_right h _),
    lt_of_mul_lt_mul_left hbig (Nat.zero_le _),hn.2.2,
    (Nat.le_mul_of_pos_left _ hp').trans hK,rfl⟩

def Enough (F : Finset ℕ) (q n r s : ℕ) :=
  Eligible F q n ∧ ∃ a : ℕ, r^a ∣ n ∧ n ≤ (r^a)^F.card ∧ (s ∣ n ∨ n = r^a)

def Realizes (F : Finset ℕ) (q n : ℕ) (l h : ℝ) :=
  ∃ P Q : ℕ, Supported F P ∧ Supported F Q ∧
    l*q < P ∧ (P:ℝ) < h*q ∧ q < Q ∧ Signed q (P*Q) 1 ∧ Q ≤ n

theorem fixed_pair (F : Finset ℕ) (p r s : ℕ) (hp : Primes p r s)
    (hr : r ∈ F) (hs : s ∈ F) (l h : ℝ) (hl : 1 ≤ l) (hlt : l < h) (hh : h ≤ 2) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ v : ℕ in atTop,
      ∀ n, Enough F (p^v) n r s → Realizes F (p^v) (n^K) l h := by
  obtain ⟨M,hm⟩ := numerator r s hp.2.1 hp.2.2.1 hp.2.2.2.2.2 l h (by linarith) hlt
  let k := M+4*F.card+4
  filter_upwards [eventually_ge_atTop (extra p r s * k)] with K hK
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.1.one_lt : 1 < (p:ℝ))
  have hv' := tendsto_pow_atTop_atTop_of_one_lt hp.1.one_lt
  filter_upwards [ht.eventually hm,hv'.eventually (eventually_ge_atTop 16)] with v hv hq
  rintro n ⟨he,a,hdiv,hmax,hsecond⟩
  obtain ⟨L,hL,hsL,hge,hle,hel⟩ := enrich hp hr hs a v he hsecond
  obtain ⟨u,w,hw,h₁,h₂⟩ := hv
  let P := smooth r s u w
  have pp := hp.1.pos
  have hr' := hp.2.1.pos
  have hs' := hp.2.2.1.pos
  have hp' : P < 2*p^v := by
    exact_mod_cast h₂.trans_le (mul_le_mul_of_nonneg_right hh (by positivity))
  have hA : u ≤ a*k := by
    apply (Nat.pow_le_pow_iff_right hp.2.1.one_lt).mp
    have hbig := expand _ _ 4 hq he.large le_rfl
    apply le_of_lt
    calc
      r^u ≤ P := Nat.le_mul_of_pos_right _ (pow_pos hs' _)
      _ < 2*p^v := hp'
      _ ≤ 2*p^v*p^v := Nat.le_mul_of_pos_right _ (by omega)
      _ < n^4 := hbig
      _ ≤ ((r^a)^F.card)^4 := Nat.pow_le_pow_left hmax 4
      _ ≤ r^(a*k) := by
        rw [← pow_mul,pow_mul r a k]
        exact Nat.pow_le_pow_right (pow_pos hr' _) (by unfold k;omega)
  have hd : P ∣ L^k := by
    apply (((Nat.coprime_primes hp.2.1 hp.2.2.1).mpr hp.2.2.2.2.2).pow_left u
      |>.pow_right w).mul_dvd_of_dvd_of_dvd
    · apply (Nat.pow_dvd_pow r hA).trans
      rw [pow_mul]; exact pow_dvd_pow_of_dvd (hdiv.trans hL) k
    exact (Nat.pow_dvd_pow s (show w ≤ k by unfold k;omega)).trans (pow_dvd_pow_of_dvd hsL k)
  have hsP : Supported F P := ((base_supported hp.2.1 hr).pow u).mul
    ((base_supported hp.2.2.1 hs).pow w)
  have hne : 1 < L^k := one_lt_pow₀ hel.1 (by unfold k;omega)
  have hex : Eligible F (p^v) (L^k) :=
    ⟨hne,hel.2.1.pow k,by simpa using hel.2.2.pow k⟩
  have hbig : P*p^v < L^k := (Nat.mul_le_mul_right _ hp'.le).trans_lt
    (expand _ _ _ hq hel.large (by unfold k;omega))
  have hk' : L^k ≤ n^K := (Nat.pow_le_pow_left hle k).trans
    (by rw [← pow_mul];exact Nat.pow_le_pow_right (by have := he.1;omega) hK)
  obtain ⟨Q,hQ,ht',hm',hk,_⟩ := divisor _ _ _ _ _ hex hd (by unfold P smooth; positivity)
    hbig hk'
  exact ⟨P,Q,hsP,hQ,by rw [Nat.cast_pow];exact h₁,by rw [Nat.cast_pow];exact h₂,ht',hm',hk⟩

end SmoothConvergents
