module

public import MobiusDigits.Product

@[expose] public section
noncomputable section
namespace MobiusDigits
open Filter Finset
open scoped Topology

variable {u : ℕ → ℤ} {m M n : ℕ} {a : (ZMod m)ˣ}

theorem supported (hu : valid u) (hn : arith u n ≠ 0) (ha : (n:ZMod m) = a.val) : active u a := by
  classical
  obtain ⟨s,hs,hg⟩ := gcd_finite hu
  let g := s.gcd id
  have hn' : n ≠ 0 := by intro he; simp [he,arith] at hn
  have hv : ∀ p ∈ n.primeFactors, u (n.factorization p) ≠ 0 :=
    prod_ne_zero_iff.mp (by simpa only [arith,ite_eq_right hn'] using hn)
  have hd := (hg g).mp (dvd_refl _)
  have hp : g ≠ 0 := by
    obtain ⟨e,he,he'⟩ := hu.2.2.2
    intro hz
    have h := hd e he'
    rw [hz,zero_dvd_iff] at h
    omega
  let v := ∏ p ∈ n.primeFactors, p^(n.factorization p/g)
  have he : v^g = n := by
    unfold v
    rw [← prod_pow]
    refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hn').symm
    exact prod_congr rfl fun p h => by rw [← pow_mul,Nat.div_mul_cancel (hd _ (hv _ h))]
  have hva : (v:ZMod m)^g = a.val := by rw [← Nat.cast_pow,he,ha]
  have hvu : IsUnit (v:ZMod m) := (isUnit_pow_iff hp).mp (hva.symm ▸ a.isUnit)
  exact ⟨g,hg,hvu.unit,Units.ext (by rw [Units.val_pow_eq_pow_val,hvu.unit_spec,hva])⟩

theorem realize [NeZero m] (hu : valid u) (hM : 0 < M) (s : Finset ℕ)
    (hs : ∀ e ∈ s, u e ≠ 0) (z : (ZMod m)ˣ) :
    ∃ n : ℕ, 0 < n ∧ n.Coprime M ∧ (n:ZMod m) = (z^(s.gcd id)).val ∧ arith u n ≠ 0 := by
  induction s using Finset.induction_on generalizing z with
  | empty => exact ⟨1,one_pos,by simp,by simp,by simp [arith]⟩
  | @insert e s _ ih =>
    have he := hs e (mem_insert_self _ _)
    have he' : 0 < e := Nat.pos_of_ne_zero fun h => he (h.symm ▸ hu.1)
    let g := s.gcd id
    let x := z ^ (e.gcdA g)
    let y := z ^ (e.gcdB g)
    have hxy : x^e * y^g = z^(Nat.gcd e g) := by
      unfold x y
      rw [← zpow_natCast,← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,← zpow_add,
        Nat.gcd_eq_gcd_ab,mul_comm (e.gcdA g),mul_comm (e.gcdB g)]
    obtain ⟨n,hn,hc,hnz,hnu⟩ := ih (fun i hi => hs i (mem_insert_of_mem hi)) y
    obtain ⟨p,hp,hpr,hpx⟩ := Nat.forall_exists_prime_gt_and_eq_mod x.isUnit (n+M)
    have hpn := Nat.coprime_of_lt_prime hn.ne' (by omega) hpr
    have hpm := Nat.coprime_of_lt_prime hM.ne' (by omega) hpr
    refine ⟨n*p^e,Nat.mul_pos hn (pow_pos hpr.pos e),hc.mul_left (hpm.pow_left e),?_,?_⟩
    · rw [Nat.cast_mul,Nat.cast_pow,hnz,hpx,gcd_insert]
      change (y^g).val * x.val^e = (z^(e.gcd g)).val
      rw [← hxy,Units.val_mul,mul_comm];rfl
    · rw [append_prime u hn hpr hpn he']
      exact mul_ne_zero hnu he

theorem supported_iff [NeZero m] (hu : valid u) (hM : 0 < M) (a : (ZMod m)ˣ) :
    active u a ↔ ∃ n : ℕ, 0 < n ∧ n.Coprime M ∧ (n:ZMod m) = a.val ∧ arith u n ≠ 0 := by
  constructor
  · rintro ⟨g,hg,z,rfl⟩
    obtain ⟨s,hs,he⟩ := gcd_finite hu
    have h : g = s.gcd id := Nat.dvd_antisymm ((he g).mpr ((hg g).mp (dvd_refl _)))
      ((hg _).mpr ((he _).mp (dvd_refl _)))
    rw [h]
    exact realize hu hM s hs z
  · rintro ⟨n,_,_,hn,h⟩
    exact supported hu h hn

end MobiusDigits
