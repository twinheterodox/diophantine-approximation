module

public import SmoothConvergents.Relation

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Finset


/-- Distinct primes with the denominator prime listed first. -/
def Primes (p r s : ℕ) :=
  p.Prime ∧ r.Prime ∧ s.Prime ∧ p ≠ r ∧ p ≠ s ∧ r ≠ s

variable {p r s : ℕ}

theorem Primes.coprime (h : Primes p r s) : r.Coprime p ∧ s.Coprime p :=
  ⟨((Nat.coprime_primes h.1 h.2.1).mpr h.2.2.2.1).symm,
    ((Nat.coprime_primes h.1 h.2.2.1).mpr h.2.2.2.2.1).symm⟩

def part (r s : ℕ) (a b : ℤ) := r^a.toNat*s^b.toNat

theorem part_dvd (hr : r.Prime) (hs : s.Prime) (h : r ≠ s) (a b : ℤ) :
    r ∣ part r s a b ↔ 0 < a := by
  by_cases ha : 0 < a
  · exact iff_of_true (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : a.toNat ≠ 0)) _) ha
  rw [part,show a.toNat=0 by omega,pow_zero,one_mul]
  exact iff_of_false (fun hd ↦ (hr.coprime_iff_not_dvd.mp
    ((Nat.coprime_primes hr hs).mpr h)) (hr.dvd_of_dvd_pow hd)) ha

theorem part_ne (h : Primes p r s) (a b : ℤ) (hn : a ≠ 0 ∨ b ≠ 0) :
    part r s a b ≠ part r s (-a) (-b) := by
  rintro he
  obtain ⟨_,hr,hs,_,_,hrs⟩ := h
  have ht := part_dvd hr hs hrs a b
  rw [he,part_dvd hr hs hrs] at ht
  have hu := part_dvd hs hr hrs.symm b a
  have he' : part s r b a = part s r (-b) (-a) := by
    simpa only [part,mul_comm] using he
  rw [he',part_dvd hs hr hrs.symm] at hu
  omega

theorem ray_bound (h : Primes p r s) (a b : ℤ) (hn : a ≠ 0 ∨ b ≠ 0) :
    ∃ C : ℕ, 0 < C ∧ ∀ (v : ℕ) (m : ℤ), m ≠ 0 →
      Rel (p^v) r s (a*m) (b*m) → p^v ≤ C*m.natAbs := by
  let x := part r s a b
  let y := part r s (-a) (-b)
  have hc (i j : ℤ) : ¬p ∣ part r s i j := h.1.coprime_iff_not_dvd.mp
    (((h.coprime.1.pow_left i.toNat).mul_left (h.coprime.2.pow_left j.toNat)).symm)
  have hp := h.1.pos
  refine ⟨(factor p x y + factor p y x)*2,by unfold factor;positivity,?_⟩
  intro v m hm hr
  let M := m.natAbs
  have hm' : 0 < M := Int.natAbs_pos.mpr hm
  have he : Rel (p^v) r s (a*M) (b*M) := by
    rcases le_total 0 m with h'|h'
    · simpa only [M,Int.natCast_natAbs,abs_of_nonneg h'] using
        (show Rel (p^v) r s (a*m.natAbs) (b*m.natAbs) by rw [Int.natCast_natAbs,abs_of_nonneg h'];exact hr)
    · unfold M
      rw [Int.natCast_natAbs,abs_of_nonpos h']
      simpa using hr.scale (-1)
  have eq (z : ℤ) : z*(M:ℤ) = ↑(z.toNat*M) - (↑((-z).toNat*M) : ℤ) := by
    rw [Nat.cast_mul,Nat.cast_mul,← sub_mul,Int.toNat_sub_toNat_neg]
  rw [eq a,eq b] at he
  have hmod : x^M ≡ y^M [MOD p^v] := by
    unfold x y part
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
    exact to_diff (h.coprime.1.pow_right v) (h.coprime.2.pow_right v) he
  rw [mul_assoc]
  rcases lt_or_gt_of_ne (part_ne h a b hn) with hlt|hgt
  · exact (unit_bound p y x h.1 hlt (hc _ _) (hc _ _) M v hm'
      (Or.inl ((ZMod.natCast_eq_natCast_iff ..).mpr hmod.symm))).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  exact (unit_bound p x y h.1 hgt (hc _ _) (hc _ _) M v hm'
    (Or.inl ((ZMod.natCast_eq_natCast_iff ..).mpr hmod))).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

end SmoothConvergents
