module

public import SmoothConvergents.Cover

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Finset


theorem determinant_bound {p r s C v t : ℕ} {a b i j : ℤ}
    (h : Rel (p^v) r s a b) (hi : Rel (p^v) r s i j) (hn : i*b ≠ j*a)
    (ha : a.natAbs ≤ t) (hb : b.natAbs ≤ t)
    (hC : ∀ m : ℤ, m ≠ 0 → Rel (p^v) r s m 0 → p^v ≤ C*m.natAbs) :
    p^v ≤ C*((i.natAbs+j.natAbs)*t) := by
  have hk : Rel (p^v) r s (i*b-j*a) 0 := by
    convert hi.combine h b (-j) using 1 <;>ring
  apply (hC _ (sub_ne_zero.mpr hn) hk).trans
  apply Nat.mul_le_mul_left
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul,add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_left _ ha)

theorem sqrt_cancel (p q m : ℕ) (hq : 0 < q) (h : q ≤ m*(q*p).sqrt) :
    q ≤ m^2*p := by
  have hi := Nat.pow_le_pow_left h 2
  rw [mul_pow,pow_two q,pow_two (q*p).sqrt] at hi
  apply le_of_mul_le_mul_left _ hq
  calc
    q*q ≤ m^2*(q*p) := hi.trans (Nat.mul_le_mul_left _ (Nat.sqrt_le _))
    _ = _ := by ring

/-- At arbitrarily high levels every positive signed solution is large.
From every numerator one can simultaneously reach a positive solution
by adding two exponents of square-root size. -/
theorem balanced (p r s : ℕ) (hp : Primes p r s) :
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ v ≥ N,
      (∀ A B : ℕ, A+B ≠ 0 → Signed (p^v) (r^A*s^B) 1 → p^v ≤ (C*(A+B))^2*p) ∧
      (∀ u w : ℕ, ∃ i j : ℕ, (p^(v+1)).sqrt ≤ i ∧ i ≤ 5*(p^(v+1)).sqrt ∧
        (p^(v+1)).sqrt ≤ j ∧ j ≤ 5*(p^(v+1)).sqrt ∧ r^(u+i)*s^(w+j) ≡ 1 [MOD p^v]) := by
  obtain ⟨C,hC,hc⟩ := ray_bound hp 1 0 (by simp)
  refine ⟨C*2,by omega,?_⟩
  intro N
  obtain ⟨v,hv,a,b,c,d,h,k,hn,ha,hb,hc',hd⟩ := independent p r s hp N
  refine ⟨v,hv,?_,box _ _ _ _ a b c d h k hn ha hb hc' hd
    (hp.coprime.1.pow_right _) (hp.coprime.2.pow_right _)⟩
  intro A B hne hs
  have hh : Rel (p^v) r s (↑(2*A)) (↑(2*B)) := by
    have he : r^(2*A)*s^(2*B) ≡ r^0*s^0 [MOD p^v] := by
      rw [mul_comm 2 A,mul_comm 2 B,pow_mul,pow_mul,← mul_pow]
      simpa using hs.square
    simpa using of_diff he
  have hu : ∀ m : ℤ, m ≠ 0 → Rel (p^v) r s m 0 → p^v ≤ C*m.natAbs := by
    simpa using hc v
  have hlt : p^v ≤ C*((Int.natAbs (↑(2*A))+Int.natAbs (↑(2*B)))*(p^(v+1)).sqrt) := by
    by_cases h1 : (↑(2*A):ℤ)*b = (↑(2*B):ℤ)*a
    · have h2 : (↑(2*A):ℤ)*d ≠ (↑(2*B):ℤ)*c := by
        intro he
        exact hn (parallel (c:=↑(2*A)) (d:=↑(2*B)) (by omega)
          (by linarith only [h1]) he)
      exact determinant_bound k hh h2 hc' hd hu
    exact determinant_bound h hh h1 ha hb hu
  apply sqrt_cancel _ _ _ (pow_pos hp.1.pos _)
  rw [pow_succ,Int.natAbs_natCast,Int.natAbs_natCast,← mul_add,← mul_assoc,← mul_assoc] at hlt
  exact hlt

end SmoothConvergents
