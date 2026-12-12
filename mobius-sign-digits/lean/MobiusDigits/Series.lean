module

public import MobiusDigits.Isolation
public import MobiusDigits.Gap

@[expose] public section
noncomputable section
namespace MobiusDigits
open Filter Finset
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {I : Type}
variable {ι : K →+* ℝ} {β : K} {m : ℕ} {u : ℕ → ℤ}

def G {m : ℕ} (u : ℕ → ℤ) (a : (ZMod m)ˣ) (z : ℝ) :=
  ∑' n : ℕ, if (n:ZMod m) = a.val then (arith u n:ℝ) * z^n else 0

omit [NumberField K] in
theorem digit_sum (hβ : Pisot ι β) (hu : valid u) (a : (ZMod m)ˣ) {r : ℕ} (hr : 0 < r) :
    HasSum (fun j : ℕ => (digit u a r j : ℝ) * (ι β)⁻¹^j) (G u a ((ι β)⁻¹^r)) := by
  have hp := zero_lt_one.trans hβ.1
  have hg : Summable (fun j : ℕ => (digit u a r j : ℝ) * (ι β)⁻¹^j) := by
    refine (geometric hβ).summable.of_norm_bounded fun j => ?_
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (ι β)⁻¹^j)]
    apply mul_le_of_le_one_left (by positivity)
    rw [Real.norm_eq_abs,← Int.cast_abs]
    have hb : |digit u a r j| ≤ 1 := by unfold digit;split; exact bound hu _;simp
    exact_mod_cast hb
  let f := fun j : ℕ => (digit u a r j : ℝ) * (ι β)⁻¹^j
  have hs : Function.support f ⊆ Set.range (r * ·) := by
    intro j hj
    by_contra h
    exact hj (by simp [f,digit,show ¬ r ∣ j by simpa [Set.mem_range,dvd_def,eq_comm] using h])
  have H : HasSum f (∑' n, f n) := hg.hasSum
  suffices he : (∑' n, f n) = G u a ((ι β)⁻¹^r) from he ▸ H
  rw [← (mul_right_injective₀ hr.ne').tsum_eq hs]
  refine tsum_congr fun n => ?_
  simp [f,digit,Nat.mul_div_cancel_left _ hr,pow_mul,apply_ite (Int.cast : ℤ → ℝ),ite_mul]

omit [NumberField K] in
theorem alphabet (s : Finset I) (u : I → ℕ → ℤ) (a : I → (ZMod m)ˣ)
    (r : I → ℕ) (c : I → K) (hu : ∀ i ∈ s, valid (u i)) :
    (Set.range (combo s u a r c)).Finite := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold combo
    simp
  | @insert t s ht ih =>
    let d (n : ℕ) := digit (u t) (a t) (r t) n
    have hd : (Set.range d).Finite := by
      refine (Set.finite_Icc (-1:ℤ) 1).subset ?_
      rintro _ ⟨n,rfl⟩
      apply Set.mem_Icc.mpr
      apply abs_le.mp
      unfold d digit
      split
      · exact bound (hu _ (mem_insert_self _ _)) _
      · simp
    have hf := ih (fun i hi => hu _ (mem_insert_of_mem hi))
    refine ((hd.prod hf).image (fun p => c t * (p.1:K) + p.2)).subset ?_
    rintro _ ⟨n,rfl⟩
    exact ⟨(d n,combo s u a r c n),⟨Set.mem_range_self _,Set.mem_range_self _⟩,
      by simp [combo,ht,d]⟩

theorem outside [NeZero m] (hβ : Pisot ι β) (s : Finset I) (hs : s.Nonempty)
    (u : I → ℕ → ℤ) (a : I → (ZMod m)ˣ) (r : I → ℕ) (c : I → K)
    (hu : ∀ i ∈ s, valid (u i)) (ha : ∀ i ∈ s, active (u i) (a i))
    (hr : ∀ i ∈ s, 0 < r i) (hc : ∀ i ∈ s, c i ≠ 0)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, r i = r j → a i = a j → u i = u j → i = j)
    (S : K) :
    (∑ i ∈ s, ι (c i) * G (u i) (a i) ((ι β)⁻¹^(r i))) ≠ ι S := by
  intro he
  apply isolated hβ (alphabet s u a r c hu) (isolation s hs u a r c hu ha hr hc hdist) S
  have h := hasSum_sum (s := s) fun i hi =>
    (digit_sum hβ (hu i hi) (a i) (hr i hi)).mul_left (ι (c i))
  rw [he] at h
  refine h.congr_fun fun n => ?_
  simp only [combo,map_sum,map_mul,map_intCast,sum_mul,mul_assoc]

theorem independence [NeZero m] (hβ : Pisot ι β) (s : Finset I)
    (u : I → ℕ → ℤ) (a : I → (ZMod m)ˣ) (r : I → ℕ) (c : I → K)
    (hu : ∀ i ∈ s, valid (u i)) (ha : ∀ i ∈ s, active (u i) (a i))
    (hr : ∀ i ∈ s, 0 < r i)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, r i = r j → a i = a j → u i = u j → i = j)
    (b : K) (he : ι b + (∑ i ∈ s, ι (c i) * G (u i) (a i) ((ι β)⁻¹^(r i))) = 0) :
    b = 0 ∧ ∀ i ∈ s, c i = 0 := by
  classical
  have hz : ∀ i ∈ s, c i = 0 := by
    by_contra! hn
    obtain ⟨i,hi,hc⟩ := hn
    apply outside hβ (s.filter (fun j => c j ≠ 0)) ⟨i,mem_filter.mpr ⟨hi,hc⟩⟩ u a r c
      (fun j hj => hu _ (mem_filter.mp hj).1) (fun j hj => ha _ (mem_filter.mp hj).1)
      (fun j hj => hr _ (mem_filter.mp hj).1) (fun j hj => (mem_filter.mp hj).2)
      (fun j hj l hl => hdist _ (mem_filter.mp hj).1 _ (mem_filter.mp hl).1) (-b)
    rw [map_neg,← eq_neg_of_add_eq_zero_right he]
    exact sum_subset (filter_subset _ _) (by
      intro j hj h
      have h0 : c j = 0 := Classical.byContradiction fun hn => h (mem_filter.mpr ⟨hj,hn⟩)
      simp [h0])
  rw [sum_eq_zero (fun i hi => by simp [hz i hi]),add_zero] at he
  exact ⟨(map_eq_zero ι).mp he,hz⟩

end MobiusDigits
