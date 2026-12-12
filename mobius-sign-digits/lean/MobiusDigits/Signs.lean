module

public import MobiusDigits.Series

@[expose] public section
noncomputable section
namespace MobiusDigits
open Filter Finset
open scoped Topology

def pm (b : Bool) (e : ℕ) : ℤ := if e = 1 then (if b then 1 else -1) else 0

def signSeries {m : ℕ} (a : (ZMod m)ˣ) (ε : ℤ) (z : ℝ) :=
  ∑' n : ℕ, if (n:ZMod m) = a.val ∧ ArithmeticFunction.moebius n = ε then z^n else 0

theorem pm_valid (b : Bool) : valid (pm b) := by
  refine ⟨by simp [pm],fun e => ?_,⟨2,by decide,by simp [pm]⟩,⟨1,one_pos,?_⟩⟩
  · unfold pm;split_ifs <;> norm_num
  · cases b <;> simp [pm]

theorem pm_active {m : ℕ} (a : (ZMod m)ˣ) (b : Bool) : active (pm b) a := by
  refine ⟨1,fun d => ⟨fun hd e _ => hd.trans (one_dvd _),fun h => h 1 ?_⟩,a,pow_one a⟩
  cases b <;> simp [pm]

theorem mu (n : ℕ) : arith (pm false) n = ArithmeticFunction.moebius n := by
  by_cases hn : n = 0
  · simp [arith,hn]
  rw [arith,ite_eq_right hn,
    ArithmeticFunction.isMultiplicative_moebius.multiplicative_factorization _ hn]
  change (∏ p ∈ n.primeFactors, _) = ∏ p ∈ n.primeFactors, ArithmeticFunction.moebius (p^n.factorization p)
  refine prod_congr rfl fun p hp => ?_
  have h := Nat.prime_of_mem_primeFactors hp
  have he : 1 ≤ n.factorization p := (h.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hp)
  rw [ArithmeticFunction.moebius_apply_prime_pow h (by omega)]
  simp [pm]

theorem mu_sq (n : ℕ) : arith (pm true) n = ArithmeticFunction.moebius n ^ 2 := by
  rw [← mu]
  by_cases hn : n = 0
  · simp [arith,hn]
  simp only [arith,ite_eq_right hn, ← prod_pow]
  refine prod_congr rfl fun p hp => ?_
  simp [pm]

theorem pm_injective : Function.Injective pm := by
  intro i j h
  have he := congrFun h 1
  cases i <;> cases j <;> simp_all [pm]

variable {m : ℕ} {z : ℝ}

theorem sign_sum (a : (ZMod m)ˣ) (ε : ℤ) (hz : |z| < 1) :
    HasSum (fun n : ℕ => if (n:ZMod m) = a.val ∧ ArithmeticFunction.moebius n = ε then z^n else 0)
      (signSeries a ε z) := by
  apply Summable.hasSum
  refine (summable_geometric_of_lt_one (abs_nonneg _) hz).of_norm_bounded fun n => ?_
  split
  · rw [norm_pow,Real.norm_eq_abs]
  · rw [norm_zero];positivity

theorem coordinates (a : (ZMod m)ˣ) (hz : |z| < 1) :
    G (pm true) a z = signSeries a 1 z + signSeries a (-1) z ∧
    G (pm false) a z = signSeries a 1 z - signSeries a (-1) z := by
  have h (n : ℕ) : ArithmeticFunction.moebius n = 0 ∨
      ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
    have hb := bound (pm_valid false) n
    rw [mu,abs_le] at hb
    omega
  have hp := sign_sum a 1 hz
  have hn := sign_sum a (-1) hz
  constructor
  · refine ((hp.add hn).congr_fun ?_).tsum_eq
    intro n
    rw [mu_sq]
    rcases h n with he|he|he <;> simp [he]
  · refine ((hp.sub hn).congr_fun ?_).tsum_eq
    intro n
    rw [mu]
    rcases h n with he|he|he <;> simp [he]
    split <;> simp

theorem two_pisot : Pisot (algebraMap ℚ ℝ) 2 := by
  refine ⟨by norm_num,by rw [show (2:ℚ) = 1+1 by norm_num];exact isIntegral_one.add isIntegral_one,?_⟩
  intro φ hφ
  exact (hφ (Subsingleton.elim _ _)).elim

end MobiusDigits
