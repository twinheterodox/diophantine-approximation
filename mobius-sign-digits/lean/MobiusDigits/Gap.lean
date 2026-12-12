module

public import MobiusDigits.Bounds

@[expose] public section
noncomputable section
namespace MobiusDigits
open Filter Finset
open scoped Topology

variable {K : Type} [Field K] [NumberField K]
variable {ι : K →+* ℝ} {β : K} {c : ℕ → K} {S : K}

theorem finite_states (hβ : Pisot ι β) (hc : (Set.range c).Finite)
    (hs : HasSum (fun n => ι (c n) * (ι β)⁻¹^n) (ι S)) :
    (Set.range (state β c S)).Finite := by
  classical
  let := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  let := Algebra.IsAlgebraic.trans ℤ ℚ K
  obtain ⟨d,hd,hD⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (hc.insert S).toFinset
  have hsc (x : K) (hx : x ∈ insert S (Set.range c)) : IsIntegral ℤ ((d:K)*x) := by
    simpa only [zsmul_eq_mul] using hD x ((hc.insert S).mem_toFinset.mpr hx)
  have hint (k : ℕ) : IsIntegral ℤ ((d:K) * state β c S k) := by
    induction k with
    | zero => exact hsc S (by simp)
    | succ n ih =>
      rw [state,mul_left_comm,mul_sub]
      exact hβ.2.1.mul (ih.sub (hsc _ (Set.mem_insert_of_mem _ (Set.mem_range_self n))))
  have hh (φ : K →+* ℂ) : ∃ M : ℝ, ∀ k, ‖φ (state β c S k)‖ ≤ M := by
    by_cases he : φ = Complex.ofRealHom.comp ι
    · subst φ
      obtain ⟨M,h⟩ := real_bound hβ hc hs
      refine ⟨M,fun k => ?_⟩
      change ‖(ι (state β c S k) : ℂ)‖ ≤ M
      rw [Complex.norm_real]
      exact h k
    exact other_bound φ (hβ.2.2 φ he) hc S
  choose M hM using hh
  obtain ⟨B,hB⟩ := Finite.exists_le (fun φ : K →+* ℂ => ‖φ (d:K)‖ * M φ)
  refine Set.Finite.of_finite_image (f := fun x : K => (d:K)*x)
    ((NumberField.Embeddings.finite_of_norm_le K ℂ B).subset ?_)
    (mul_right_injective₀ (show (d:K) ≠ 0 by exact_mod_cast hd)).injOn
  rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
  refine ⟨hint k, fun φ => ?_⟩
  rw [map_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left (hM φ k) (norm_nonneg _)).trans (hB φ)

omit [NumberField K] in
theorem gap_zero (hβ : Pisot ι β) {s : Finset K} (h : ∀ n, state β c S n ∈ s)
    {x : ℕ} (hz : ∀ i < s.card, c (x+i) = 0) : state β c S x = 0 := by
  have eq (i : ℕ) (hi : i ≤ s.card) : state β c S (x+i) = β^i * state β c S x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← add_assoc,state,hz i hi,sub_zero,ih (by omega),pow_succ',mul_assoc]
  obtain ⟨i,hi,j,hj,hij,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show s.card < (range (s.card+1)).card by simp)
    (f := fun i => state β c S (x+i)) (fun _ _ => h _)
  rw [eq i (Nat.le_of_lt_succ (mem_range.mp hi)),eq j (Nat.le_of_lt_succ (mem_range.mp hj))] at he
  by_contra hv
  have hpow := congrArg ι (mul_right_cancel₀ hv he)
  rw [map_pow,map_pow] at hpow
  exact hij ((pow_right_strictMono₀ hβ.1).injective hpow)

/-- A finite alphabet with nonzero isolated digits has no value in the base field. -/
theorem isolated (hβ : Pisot ι β) (hc : (Set.range c).Finite)
    (hg : ∀ L : ℕ, ∃ x > L, c x ≠ 0 ∧
      ∀ j : ℕ, x ≤ j + L → j ≤ x + L → j ≠ x → c j = 0)
    (S : K) : ¬ HasSum (fun n => ι (c n) * (ι β)⁻¹^n) (ι S) := by
  intro hs
  have hf := finite_states hβ hc hs
  let s := hf.toFinset
  have hm (n : ℕ) : state β c S n ∈ s := hf.mem_toFinset.mpr (Set.mem_range_self _)
  obtain ⟨x,hx,hc',h⟩ := hg (s.card + 1)
  have left := gap_zero hβ hm (x := x-s.card) (fun i hi => h _ (by omega) (by omega) (by omega))
  have right := gap_zero hβ hm (x := x+1) (fun i hi => h _ (by omega) (by omega) (by omega))
  have grow (i : ℕ) (hi : i ≤ s.card) : state β c S (x-s.card+i) = 0 := by
    induction i with
    | zero => simpa using left
    | succ i ih =>
      rw [← add_assoc,state,ih (by omega),h _ (by omega) (by omega) (by omega),sub_zero,mul_zero]
  have H := grow s.card le_rfl
  rw [Nat.sub_add_cancel (by omega)] at H
  have hp : β ≠ 0 := fun he => by have hh := hβ.1;rw [he,map_zero] at hh;norm_num at hh
  rw [state,H,zero_sub] at right
  exact mul_ne_zero hp (neg_ne_zero.mpr hc') right

end MobiusDigits
