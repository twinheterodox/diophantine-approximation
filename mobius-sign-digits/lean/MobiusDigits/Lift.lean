module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Data.Nat.ChineseRemainder

@[expose] public section
noncomputable section
namespace MobiusDigits
open Filter Finset
open scoped Topology

variable {A q e v s M : ℕ} {h : ℤ}

def expr (A e : ℕ) (h : ℤ) (v : ℕ) : ℤ := A * (v:ℤ)^e + h

theorem root (hA : 0 < A) (he : 0 < e) (hh : h ≠ 0) (hM : 0 < M) :
    ∃ q v : ℕ, q.Prime ∧ ¬ q ∣ M ∧ ¬ q ∣ A ∧ ¬ q ∣ e ∧ ¬ q ∣ v ∧ (q:ℤ) ∣ expr A e h v := by
  let B := 3*M*A*e*h.natAbs
  have hp : 3 ≤ B := by
    have : 0 < h.natAbs := by omega
    unfold B
    exact le_trans (le_trans (le_trans (Nat.le_mul_of_pos_right 3 hM)
      (Nat.le_mul_of_pos_right _ hA)) (Nat.le_mul_of_pos_right _ he)) (Nat.le_mul_of_pos_right _ this)
  let v := h.natAbs*B
  let X := A*v^(e-1)*B
  have hv : 0 < v := Nat.mul_pos (by omega) (by omega)
  have hX : 3 ≤ X := hp.trans (Nat.le_mul_of_pos_left B (by positivity))
  have hf : expr A e h v = (X:ℤ) * |h| + h := by
    rw [expr,show e = e-1+1 by omega,pow_succ]
    simp only [X,v,Nat.cast_pow,Nat.cast_mul,Int.natCast_natAbs]
    ring
  obtain ⟨z,hz,hz'⟩ : ∃ z : ℤ, z.natAbs ≠ 1 ∧ expr A e h v = |h| * z ∧
      ∀ q : ℕ, q ∣ B → q ∣ z.natAbs → q ∣ 1 := by
    have hd (q) (hq : q ∣ B) : q ∣ X := dvd_mul_of_dvd_right hq _
    rcases lt_or_gt_of_ne hh with ht|ht
    · refine ⟨(X:ℤ)-1,by omega,by rw [hf,abs_of_neg ht];ring,?_⟩
      intro q hq hz
      rw [show ((X:ℤ)-1).natAbs = X-1 by omega] at hz
      simpa [show X-(X-1) = 1 by omega] using Nat.dvd_sub (hd q hq) hz
    · refine ⟨(X:ℤ)+1,by omega,by rw [hf,abs_of_pos ht];ring,?_⟩
      intro q hq hz
      rw [show ((X:ℤ)+1).natAbs = X+1 by omega] at hz
      exact (Nat.dvd_add_iff_right (hd q hq)).mpr hz
  obtain ⟨q,hq,hqz⟩ := Nat.exists_prime_and_dvd hz
  have hn : ¬ q ∣ B := fun hd => hq.not_dvd_one (hz'.2 q hd hqz)
  have ht : ¬ q ∣ h.natAbs := fun h => hn (dvd_mul_of_dvd_right h _)
  refine ⟨q,v,hq,?_,?_,?_,fun h => (hq.dvd_mul.mp h).elim ht hn,?_⟩
  · exact fun h => hn (by unfold B; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
  · exact fun h => hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  · exact fun h => hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  · rw [hz'.1]
    exact dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mp (by simpa using hqz)) _

theorem lift_step (hq : q.Prime) (ha : ¬ q ∣ A) (he : ¬ q ∣ e) (hv : ¬ q ∣ v)
    (hs : 0 < s) (hr : (q:ℤ)^s ∣ expr A e h v) (b : ℤ) :
    ∃ w : ℕ, ¬ q ∣ w ∧ (q:ℤ)^(s+1) ∣ expr A e h w - (q:ℤ)^s * b := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨y,hy⟩ := hr
  let D : ℤ := A * (v:ℤ)^(e-1) * e
  have hD : (D:ZMod q) ≠ 0 := by
    simp only [D,Int.cast_mul,Int.cast_natCast,Int.cast_pow]
    exact mul_ne_zero (mul_ne_zero (mt (ZMod.natCast_eq_zero_iff _ q).mp ha)
      (pow_ne_zero _ (mt (ZMod.natCast_eq_zero_iff _ q).mp hv))) (mt (ZMod.natCast_eq_zero_iff _ q).mp he)
  let t := (((b:ZMod q)-y)/D).val
  have ht : (q:ℤ) ∣ y + D*t - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [t,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
      mul_div_cancel₀ _ hD]
    ring
  refine ⟨v+q^s*t,fun hd => hv ((Nat.dvd_add_iff_left
    (dvd_mul_of_dvd_left (dvd_pow_self q hs.ne') t)).mpr hd),?_⟩
  obtain ⟨z,hz⟩ := sq_dvd_add_pow_sub_sub ((q:ℤ)^s * t) (v:ℤ) e
  have hh : expr A e h (v+q^s*t) - (q:ℤ)^s * b =
      (q:ℤ)^s * (y+D*t-b) + ((q:ℤ)^s)^2 * ((t:ℤ)^2 * z * A) := by
    simp only [expr,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,D] at hy ⊢
    linear_combination hy + (A:ℤ) * hz
  rw [hh]
  exact dvd_add (by rw [pow_succ]; exact mul_dvd_mul_left _ ht)
    (dvd_mul_of_dvd_left (by rw [← pow_mul]; exact pow_dvd_pow _ (by omega)) _)


theorem lift_exact (hA : 0 < A) (he : 0 < e) (hh : h ≠ 0) (hM : 0 < M) (hs : 0 < s) :
    ∃ q w : ℕ, q.Prime ∧ ¬ q ∣ M ∧ ¬ q ∣ w ∧
      ∀ v : ℕ, v ≡ w [MOD q^(s+1)] →
        (q:ℤ)^s ∣ expr A e h v ∧ ¬ (q:ℤ)^(s+1) ∣ expr A e h v := by
  obtain ⟨q,v,hq,hm,ha,he',hv,hr⟩ := root hA he hh hM
  have all (k : ℕ) (hk : 0 < k) : ∃ u : ℕ, ¬ q ∣ u ∧ (q:ℤ)^k ∣ expr A e h u := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨v,hv,by simpa using hr⟩
    | succ k hk ih =>
      obtain ⟨u,hu,heq⟩ := ih
      simpa using lift_step hq ha he' hu hk heq 0
  obtain ⟨u,hu,heq⟩ := all s hs
  obtain ⟨w,hw,hw'⟩ := lift_step hq ha he' hu hs heq 1
  refine ⟨q,w,hq,hm,hw,fun z hz => ?_⟩
  have h1 : expr A e h z ≡ expr A e h w [ZMOD (q:ℤ)^(s+1)] := by
    rw [← Nat.cast_pow]
    exact (((Int.natCast_modEq_iff.mpr hz).pow e).mul_left (A:ℤ)).add_right h
  rw [mul_one] at hw'
  have h2 := h1.trans (Int.modEq_iff_dvd.mpr hw').symm
  refine ⟨(h2.of_dvd (pow_dvd_pow _ (Nat.le_succ s))).dvd_iff.mpr (dvd_refl _),?_⟩
  intro hd
  have hc := h2.dvd_iff.mp hd
  rw [← Nat.cast_pow,← Nat.cast_pow,Int.natCast_dvd_natCast] at hc
  exact (pow_lt_pow_right₀ hq.one_lt (Nat.lt_succ_self s)).not_ge (Nat.le_of_dvd (pow_pos hq.pos _) hc)

end MobiusDigits
