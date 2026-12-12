module

public import MobiusDigits.Center

@[expose] public section
noncomputable section
namespace MobiusDigits
open Filter Finset
open scoped Topology

variable {K : Type} [Field K] [CharZero K] {I : Type} {m : ℕ} [NeZero m]

theorem isolation (s : Finset I) (hs : s.Nonempty) (u : I → ℕ → ℤ) (a : I → (ZMod m)ˣ)
    (r : I → ℕ) (c : I → K) (hu : ∀ i ∈ s, valid (u i))
    (ha : ∀ i ∈ s, active (u i) (a i)) (hr : ∀ i ∈ s, 0 < r i)
    (hc : ∀ i ∈ s, c i ≠ 0)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, r i = r j → a i = a j → u i = u j → i = j) (L : ℕ) :
    ∃ x > L, combo s u a r c x ≠ 0 ∧
       ∀ j : ℕ, x ≤ j + L → j ≤ x + L → j ≠ x → combo s u a r c j = 0 := by
  classical
  obtain ⟨t,ht,hmin⟩ := exists_min_image s r hs
  let M := m * ∏ i ∈ s, r i
  have hM : 0 < M := Nat.mul_pos (NeZero.pos _) (prod_pos hr)
  have hd (i) (hi : i ∈ s) : r i ∣ M := dvd_mul_of_dvd_right (dvd_prod_of_mem r hi) _
  let T := s.filter (fun i => r i = r t ∧ a i = a t)
  have ht' : t ∈ T := mem_filter.mpr ⟨ht,rfl,rfl⟩
  have hsep (i) (hi : i ∈ T) (hne : i ≠ t) : ∃ j > 0, u t j ≠ u i j := by
    obtain ⟨hi',hi₁,hi₂⟩ := mem_filter.mp hi
    have he : u t ≠ u i := fun h => hne (hdist i hi' t ht hi₁ hi₂ h.symm)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp he
    exact ⟨j,Nat.pos_of_ne_zero (by rintro rfl;rw [(hu t ht).1,(hu i hi').1] at hj;contradiction),hj⟩
  obtain ⟨n,e,hn,he,hne⟩ := select_center hM (a t) u t T ht' hsep (hu t ht) (ha t ht) c (hc t ht)
  have hz (i : I) : ∃ z > 0, i ∈ s → u i z = 0 := by
    by_cases hi : i ∈ s
    · obtain ⟨z,hz,h⟩ := (hu i hi).2.2.1
      exact ⟨z,hz,fun _ => h⟩
    exact ⟨1,one_pos,fun h => (hi h).elim⟩
  choose z hz₁ hz₂ using hz
  let A := r t * n
  have hA := Nat.mul_pos (hr t ht) hn.1
  change 0 < A at hA
  obtain ⟨p,hp,hpr,hp1,hp'⟩ := neighbors hM hA he (s.image z)
    (fun k hk => by obtain ⟨i,_,rfl⟩ := mem_image.mp hk;exact hz₁ i) L
  have hpn := Nat.coprime_of_lt_prime hn.1.ne'
    (show n < p from lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (hr t ht)) (by change A < p;omega)) hpr
  have hpm := Nat.coprime_of_lt_prime hM.ne' (by omega) hpr
  have heq : (p:ZMod m) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ m).mpr (hp1.of_dvd (dvd_mul_right _ _))
  have hnl : eligible M (a t) (n*p^e) := ⟨Nat.mul_pos hn.1 (pow_pos hpr.pos _),
    hn.2.1.mul_left (hpm.pow_left _),by rw [Nat.cast_mul,Nat.cast_pow,heq,one_pow,mul_one,hn.2.2]⟩
  have hl : L < A*p^e := lt_of_lt_of_le (show L < p by omega)
    ((Nat.le_self_pow he.ne' p).trans (Nat.le_mul_of_pos_left _ hA))
  refine ⟨A*p^e,hl,?_,kills_neighbor s u a r c hd z (fun i h => ⟨hz₁ i,hz₂ i h⟩) hp'⟩
  rw [show A*p^e = r t*(n*p^e) by unfold A; ring, center_value s u a r c t (hr t ht) hmin hd hnl]
  simp_rw [append_prime _ hn.1 hpr hpn he]
  exact hne

end MobiusDigits
