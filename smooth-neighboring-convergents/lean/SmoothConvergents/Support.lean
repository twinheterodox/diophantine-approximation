module

public import SmoothConvergents.Single
public import SmoothConvergents.Two
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset


def Supported (F : Finset ℕ) (n : ℕ) := ∀ r : ℕ, r.Prime → r ∣ n → r ∈ F

def Eligible (F : Finset ℕ) (q n : ℕ) := 1 < n ∧ Supported F n ∧ Signed q n 1

def Minimum (F : Finset ℕ) (q n : ℕ) :=
  Eligible F q n ∧ ∀ m, Eligible F q m → n ≤ m

variable {F : Finset ℕ} {p q m n r s : ℕ}

theorem Supported.mul (hm : Supported F m) (hn : Supported F n) : Supported F (m*n) := by
  intro t ht hd
  exact (ht.dvd_mul.mp hd).elim (hm t ht) (hn t ht)

theorem Supported.pow (hn : Supported F n) (a : ℕ) : Supported F (n^a) :=
  fun t ht hd ↦ hn t ht (ht.dvd_of_dvd_pow hd)

theorem base_supported (hr : r.Prime) (hm : r ∈ F) : Supported F r := by
  intro t ht hd
  exact (hr.dvd_iff_eq ht.ne_one).mp hd ▸ hm

theorem Eligible.large (h : Eligible F q n) : q ≤ n+1 := by
  have hn := h.1
  rcases h.2.2 with he|he
  · have ht := (ZMod.natCast_eq_natCast_iff ..).mp he
    by_contra! hq
    exact hn.ne' (ht.eq_of_lt_of_lt (by omega) (by omega))
  apply Nat.le_of_dvd (by omega)
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast at he ⊢
  rw [he,neg_add_cancel]

theorem dominant (h : Eligible F q n) (hf : 1 < F.card) :
    ∃ r ∈ F, ∃ s ∈ F, r ≠ s ∧ ∃ a : ℕ, r^a ∣ n ∧ n ≤ (r^a)^F.card ∧
      (s ∣ n ∨ n = r^a) := by
  have hn := h.1
  obtain ⟨t,ht,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hsub : n.primeFactors ⊆ F := fun u hu ↦
    h.2.1 u (Nat.prime_of_mem_primeFactors hu) (Nat.dvd_of_mem_primeFactors hu)
  obtain ⟨r,hr,hmax⟩ := exists_max_image n.primeFactors (fun u ↦ u^n.factorization u)
    ⟨t,Nat.mem_primeFactors.mpr ⟨ht,hd,by omega⟩⟩
  have hr' := Nat.prime_of_mem_primeFactors hr
  have he := Nat.prod_primeFactors_pow_factorization (show n ≠ 0 by omega)
  have hb := he.le.trans (prod_le_pow_card _ _ _ hmax)
  have hh : n ≤ (r^n.factorization r)^F.card :=
    hb.trans (Nat.pow_le_pow_right (pow_pos hr'.pos _) (card_le_card hsub))
  refine ⟨r,hsub hr,?_⟩
  by_cases hx : ∃ s ∈ n.primeFactors, s ≠ r
  · obtain ⟨s,hs,hsr⟩ := hx
    exact ⟨s,hsub hs,hsr.symm,_,Nat.ordProj_dvd _ _,hh,Or.inl (Nat.dvd_of_mem_primeFactors hs)⟩
  obtain ⟨s,hs,hsr⟩ := exists_mem_ne hf r
  rw [prod_eq_single_of_mem r hr (fun u hu hn ↦ (hx ⟨u,hu,hn⟩).elim)] at he
  exact ⟨s,hs,hsr.symm,_,Nat.ordProj_dvd _ _,hh,Or.inr he⟩

def extra (p r s : ℕ) := 1+s*(factor p r 1*2)

theorem enrich (hp : Primes p r s) (_hr : r ∈ F) (hs : s ∈ F) (a v : ℕ)
    (he : Eligible F (p^v) n) (hm : s ∣ n ∨ n = r^a) :
    ∃ L, n ∣ L ∧ s ∣ L ∧ n ≤ L ∧ L ≤ n^extra p r s ∧ Eligible F (p^v) L := by
  have hn := he.1
  rcases hm with hd|h
  · exact ⟨n,dvd_refl _,hd,le_rfl,le_self_pow₀ hn.le (by unfold extra;omega),he⟩
  let b := (p^v).totient
  have hb : 0 < b := Nat.totient_pos.mpr (pow_pos hp.1.pos _)
  have hq : p^v ≤ factor p r 1 * (2*a) := by
    have ha : 0 < a := by by_contra! hh;rw [h,show a=0 by omega,pow_zero] at hn;omega
    exact unit_bound p r 1 hp.1 hp.2.1.one_lt (hp.1.coprime_iff_not_dvd.mp hp.coprime.1.symm)
      hp.1.not_dvd_one a v ha (by rw [one_pow,← h];exact he.2.2)
  have hu : s^b ≤ n^(s*(factor p r 1*2)) := by
    calc
      _ ≤ (r^s)^b := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_left hp.2.1.two_le _)) _
      _ ≤ _ := by
        rw [h,← pow_mul,← pow_mul,show a*(s*(factor p r 1*2)) = s*(factor p r 1*(2*a)) by ring]
        exact Nat.pow_le_pow_right hp.2.1.pos (Nat.mul_le_mul_left _ ((Nat.totient_le _).trans hq))
  have hge := Nat.le_mul_of_pos_right n (pow_pos hp.2.2.1.pos b)
  refine ⟨n*s^b,dvd_mul_right ..,dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _,
    hge,?_,hn.trans_le hge,he.2.1.mul ((base_supported hp.2.2.1 hs).pow b),?_⟩
  · rw [extra,pow_add,pow_one];exact Nat.mul_le_mul_left _ hu
  have hx : (s:ZMod (p^v))^b=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr
      (Nat.ModEq.pow_totient (hp.coprime.2.pow_right v))
  unfold Signed
  rw [Nat.cast_mul,Nat.cast_pow,hx,mul_one]
  exact he.2.2

end SmoothConvergents
