module

public import MobiusDigits.Lift

@[expose] public section
noncomputable section
namespace MobiusDigits
open Filter Finset
open scoped Topology

variable {A M e : ℕ}

def Hits (M A e : ℕ) (p : ℤ × ℕ) (v : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ ¬ q ∣ M ∧ (q:ℤ)^p.2 ∣ expr A e p.1 v ∧
    ¬ (q:ℤ)^(p.2+1) ∣ expr A e p.1 v

theorem congruent_coprime {x y m : ℕ} (h : x ≡ y [MOD m]) (hy : y.Coprime m) : x.Coprime m := by
  apply Nat.coprime_of_dvd
  exact fun p hp hx hm => hp.not_dvd_one (hy.gcd_eq_one ▸ Nat.dvd_gcd ((h.dvd_iff hm).mp hx) hm)

theorem cover (hM : 0 < M) (hA : 0 < A) (he : 0 < e) (s : Finset (ℤ × ℕ))
    (hs : ∀ p ∈ s, p.1 ≠ 0 ∧ 0 < p.2) :
    ∃ D w : ℕ, 0 < D ∧ M ∣ D ∧ w.Coprime D ∧ w ≡ 1 [MOD M] ∧
      ∀ v, v ≡ w [MOD D] → ∀ p ∈ s, Hits M A e p v := by
  induction s using Finset.induction_on with
  | empty => exact ⟨M,1,hM,dvd_refl _,by simp,Nat.ModEq.refl _,by simp⟩
  | @insert p s hp ih =>
    obtain ⟨D,w,hD,hm,hc,hw,hold⟩ := ih fun i hi => hs _ (mem_insert_of_mem hi)
    obtain ⟨hh,hs'⟩ := hs p (mem_insert_self _ _)
    obtain ⟨q,t,hq,hqd,hqt,ht⟩ := lift_exact hA he hh hD hs'
    have hc' := ((hq.coprime_iff_not_dvd.mpr hqd).symm.pow_right (p.2+1))
    obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder hc' w t
    refine ⟨D*q^(p.2+1),z,Nat.mul_pos hD (pow_pos hq.pos _),hm.trans (dvd_mul_right _ _),
      Nat.coprime_mul_iff_right.mpr ⟨congruent_coprime hz hc,congruent_coprime hz'
        ((hq.coprime_iff_not_dvd.mpr hqt).symm.pow_right _)⟩,(hz.of_dvd hm).trans hw,?_⟩
    intro v hv i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact ⟨q,hq,fun h => hqd (h.trans hm),ht v ((hv.of_dvd (dvd_mul_left _ D)).trans hz')⟩
    · exact hold v ((hv.of_dvd (dvd_mul_right _ _)).trans hz) i hi

theorem neighbors (hM : 0 < M) (hA : 0 < A) (he : 0 < e)
    (s : Finset ℕ) (hs : ∀ k ∈ s, 0 < k) (L : ℕ) :
    ∃ p > L + A + M, p.Prime ∧ p ≡ 1 [MOD M] ∧
      ∀ j : ℕ, A*p^e ≤ j + L → j ≤ A*p^e + L → j ≠ A*p^e →
      ∀ k ∈ s, ∀ r : ℕ, r ∣ M → r ∣ j →
      ∃ q : ℕ, q.Prime ∧ (j/r).factorization q = k := by
  let t := (Icc (-(L:ℤ)) (L:ℤ)).erase 0
  obtain ⟨D,w,hD,hm,hc,hw,H⟩ := cover hM hA he (t ×ˢ s) (by
    intro i hi
    exact ⟨(mem_erase.mp (mem_product.mp hi).1).1,hs _ (mem_product.mp hi).2⟩)
  obtain ⟨p,hl,hp,hpw⟩ := Nat.forall_exists_prime_gt_and_modEq (L+A+M) hD.ne' hc
  refine ⟨p,hl,hp,(hpw.of_dvd hm).trans hw,?_⟩
  intro j hj hj' hne k hk r hr hrj
  have hh : ((j:ℤ)-(↑(A*p^e):ℤ)) ∈ t :=
    mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  obtain ⟨q,hq,hqm,h1,h2⟩ := H p hpw (_,k) (mem_product.mpr ⟨hh,hk⟩)
  have heq : expr A e ((j:ℤ)-(↑(A*p^e):ℤ)) p = j := by simp [expr]
  dsimp only at h1 h2
  rw [heq,← Nat.cast_pow,Int.natCast_dvd_natCast] at h1 h2

  have hcop := (hq.coprime_iff_not_dvd.mpr (show ¬ q ∣ r from fun h => hqm (h.trans hr))).pow_left k
  have h3 : q^k ∣ j/r := hcop.dvd_mul_left.mp (by rwa [Nat.mul_div_cancel' hrj])
  have h4 : ¬ q^(k+1) ∣ j/r := fun hh => h2 (hh.trans (Nat.div_dvd_of_dvd hrj))
  have hn : j/r ≠ 0 := fun h => h4 (by rw [h];exact dvd_zero _)
  rw [hq.pow_dvd_iff_le_factorization hn] at h3 h4
  exact ⟨q,hq,by omega⟩

end MobiusDigits
