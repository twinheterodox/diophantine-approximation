module
public import EBlocks.Kernel
public import EBlocks.PrecisionBasis
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical

variable {ι : Type} [Fintype ι] {N : ℕ} {T H D : ℝ}

def Acceptable (v : ι → ℝ) (N : ℕ) (H D : ℝ) (c a : ι → ℤ) : Prop :=
  (∀ i, |(c i:ℝ)| ≤ exp H + N + 3) ∧ (∀ i, |(a i:ℝ)| ≤ exp H + N + 3) ∧
    |∑ i, ((a i:ℝ) - exp 1 * c i) * v i| ≤ (N+3:ℝ)*exp (H-D)

def admissible (v : ι → ℝ) (N : ℕ) (H D : ℝ) : Submodule ℚ (ι → ℚ) :=
  span ℚ ((fun c : ι → ℤ => fun i => (c i:ℚ)) '' {c | ∃ a, Acceptable v N H D c a})

theorem acceptable_small {v : ι → ℝ} (c : ι → ℤ) (hc : ∀ i, |(c i:ℝ)| ≤ exp H)
    (hv : |∑ i, (c i:ℝ)*v i| ≤ exp (H-D)) :
    (fun i => (c i:ℚ)) ∈ admissible v N H D := by
  refine subset_span ⟨c,⟨0,?_,?_,?_⟩,rfl⟩
  · intro i; linarith [hc i, Nat.cast_nonneg (α := ℝ) N]
  · intro i; simp; positivity
  · simp only [Pi.zero_apply,Int.cast_zero,zero_sub,neg_mul,mul_assoc,← mul_sum,sum_neg_distrib,
      abs_neg,abs_mul,abs_of_pos (exp_pos 1)]
    exact mul_le_mul (by linarith [Real.exp_one_lt_d9, Nat.cast_nonneg (α := ℝ) N]) hv
      (abs_nonneg _) (by positivity)

theorem covers_relations {v : ι → ℝ} (hd : D ≤ T) :
    relations v T H ≤ admissible v N H D := by
  apply span_le.mpr
  rintro _ ⟨c,hc,rfl⟩
  exact acceptable_small c hc.1 (hc.2.trans (exp_le_exp.mpr (by linarith)))

variable {α γ : Type} [Fintype α] [Fintype γ] {W j k : ℕ}

theorem leading_dimension {v : Labels α γ W j k → ℝ} (s : ℕ)
    (L : Submodule ℚ (Labels α γ W j k → ℚ)) (hL : relations v T H ≤ L)
    (hu : ∀ u : Labels α γ W j k, s ≤ u.1.val → Pi.single u 1 ∈ L)
    (hr : ∀ u ∈ reduced α γ W j k s, Pi.single u 1 ∈ L) :
    Fintype.card (Labels α γ W j k) +
      finrank ℚ (space (coordinate v T H) (reduced α γ W j k s)) ≤
      finrank ℚ L + finrank ℚ (level (coordinate v T H) s) := by
  let a := coordinate v T H
  let r := relations v T H
  let q := r.liftQ L.mkQ (by rw [ker_mkQ]; exact hL)
  have hsub : space a (reduced α γ W j k s) ≤ level a s := by
    apply span_mono
    apply Set.image_mono
    intro u hu'
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hu').1).1).2
  have eq (u : Labels α γ W j k) : q (a u) = L.mkQ (Pi.single u 1) := by
    change L.mkQ _ = _
    congr 1
    ext i
    simp [Pi.single_apply]
  have hz (u : Labels α γ W j k) (hx : Pi.single u 1 ∈ L) : q (a u) = 0 := by
    rw [eq]
    exact (Quotient.mk_eq_zero L).mpr hx
  have hm : (space a (reduced α γ W j k s)).map q ≤ ⊥ := by
    rw [map_le_iff_le_comap,comap_bot]
    apply span_le.mpr
    rintro _ ⟨u,h,rfl⟩
    exact hz u (hr u h)
  have ht : ⊤ ≤ (level a s).map q := by
    intro x _
    obtain ⟨b,rfl⟩ := L.mkQ_surjective x
    have he : b = ∑ i, b i • (Pi.single i 1 : Labels α γ W j k → ℚ) := by
      ext i; simp [Finset.sum_apply,Pi.single_apply]
    rw [he,map_sum]
    apply Submodule.sum_mem
    intro u _
    rw [map_smul]
    apply Submodule.smul_mem
    by_cases h : u.1.val < s
    · exact ⟨a u,subset_span ⟨u,h,rfl⟩,eq u⟩
    · rw [show L.mkQ (Pi.single u 1) = 0 from (eq u).symm.trans (hz u (hu u (by omega)))]
      exact Submodule.zero_mem _
  have hl := rank_growth q hsub hm (show ⊤ ≤ ⊥ ⊔ (level a s).map q from ht.trans le_sup_right)
  rw [finrank_top,finrank_bot] at hl
  have hf := Submodule.finrank_quotient_add_finrank L
  rw [finrank_pi] at hf
  rw [← hf,add_comm (finrank ℚ (_ ⧸ L)),add_assoc]
  rw [zero_add] at hl
  exact Nat.add_le_add_left hl _

end EBlocks
