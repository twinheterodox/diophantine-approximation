module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section
noncomputable section
namespace MobiusDigits
open Filter Finset
open scoped Topology

def valid (u : ℕ → ℤ) : Prop :=
  u 0 = 0 ∧ (∀ e, |u e| ≤ 1) ∧ (∃ e > 0, u e = 0) ∧ (∃ e > 0, u e ≠ 0)

def arith (u : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, u (n.factorization p)

def gcdSpec (u : ℕ → ℤ) (g : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ g ↔ ∀ e, u e ≠ 0 → d ∣ e

def active {m : ℕ} (u : ℕ → ℤ) (a : (ZMod m)ˣ) : Prop :=
  ∃ g, gcdSpec u g ∧ ∃ z : (ZMod m)ˣ, z^g = a

variable {u : ℕ → ℤ} {x y n m e p : ℕ}

theorem bound (hu : valid u) (n : ℕ) : |arith u n| ≤ 1 := by
  by_cases hn : n = 0
  · simp [arith,hn]
  rw [arith,ite_eq_right hn,Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hu.2.1 _)

theorem zero_of_factor (u : ℕ → ℤ) (hp : p.Prime) (he : 0 < e)
    (h : n.factorization p = e) (hz : u e = 0) : arith u n = 0 := by
  by_cases hn : n = 0
  · simp [arith,hn]
  rw [arith,ite_eq_right hn]
  exact prod_eq_zero (Nat.mem_primeFactors.mpr
    ⟨hp,Nat.dvd_of_factorization_pos (by omega : n.factorization p ≠ 0),hn⟩)
    (show u (n.factorization p) = 0 by rw [h,hz])

theorem append_prime (u : ℕ → ℤ) (hn : 0 < n) (hp : p.Prime) (hc : p.Coprime n) (he : 0 < e) :
    arith u (n*p^e) = arith u n * u e := by
  have hne := (pow_pos hp.pos e).ne'
  have hnp := hp.coprime_iff_not_dvd.mp hc
  have hni : p ∉ n.primeFactors := fun h => hnp (Nat.dvd_of_mem_primeFactors h)
  rw [arith,arith,ite_eq_right (mul_ne_zero hn.ne' hne),ite_eq_right hn.ne',
    Nat.primeFactors_mul hn.ne' hne,Nat.primeFactors_pow _ he.ne',hp.primeFactors,
    union_comm,singleton_union,prod_insert hni,Nat.factorization_mul hn.ne' hne,hp.factorization_pow,
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hnp,zero_add,Finsupp.single_eq_same,mul_comm]
  congr 1
  exact prod_congr rfl fun q hq => by
    rw [Finsupp.add_apply,Finsupp.single_eq_of_ne (show q ≠ p by rintro rfl; contradiction),add_zero]

theorem gcd_finite (hu : valid u) : ∃ t : Finset ℕ, (∀ j ∈ t, u j ≠ 0) ∧ gcdSpec u (t.gcd id) := by
  classical
  obtain ⟨j,hj,h⟩ := hu.2.2.2
  let P (g : ℕ) := 0 < g ∧ ∃ t : Finset ℕ, (∀ i ∈ t, u i ≠ 0) ∧ t.gcd id = g
  have ex : ∃ g, P g := ⟨j,hj,{j},by simpa,by simp⟩
  obtain ⟨hg,t,ht,he⟩ := Nat.find_spec ex
  refine ⟨t,ht,fun d => ⟨?_,fun hd => Finset.dvd_gcd fun i hi => hd i (ht i hi)⟩⟩
  intro hd i hi
  have hp : 0 < i := Nat.pos_of_ne_zero fun h => hi (h.symm ▸ hu.1)
  have hh : P (Nat.gcd i (Nat.find ex)) :=
    ⟨Nat.gcd_pos_of_pos_left _ hp,insert i t,by intro a ha;rcases mem_insert.mp ha with rfl|ha;exact hi;exact ht a ha,by rw [gcd_insert,he];rfl⟩
  have eq := le_antisymm (Nat.gcd_le_right i hg) (Nat.find_min' ex hh)
  rw [he,← eq] at hd
  exact hd.trans (Nat.gcd_dvd_left _ _)

end MobiusDigits
