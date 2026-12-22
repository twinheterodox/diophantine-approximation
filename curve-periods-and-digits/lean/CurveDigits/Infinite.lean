module
public import CurveDigits.Finite
@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter IntermediateField CurveDigits.Frame
open scoped Classical
variable {F : Periods}

theorem edited_disjoint (ar : Arithmetic F) (fac : Factors) :
    F.LinearDisjoint (adjoin ℚ (generators Editable)) := by
  apply Frame.disjoint
  intro T ht
  have gen (i : T) : ∃ x : ℝ, i.val = x ∧ ∃ b, 2 ≤ b ∧ Editable b x := ht i.property
  choose x hx b hb e using gen
  unfold Editable at e
  choose c hc he using e
  obtain ⟨D,hD⟩ := (Set.finite_range c).bddAbove
  have h : CommonEdits b x := by
    refine ⟨D+1,by omega, fun N => ?_⟩
    obtain ⟨M,hm,h⟩ := ((eventually_ge_atTop (N+1)).and (eventually_all.mpr he)).exists
    refine ⟨M,by omega,fun i => ?_⟩
    have le : (c i : ℝ) ≤ ((D+1 : ℕ) : ℝ) := by
      exact_mod_cast (hD (Set.mem_range_self i)).trans (Nat.le_succ D)
    obtain ⟨v,⟨hv,blk⟩,er⟩ := h i
    exact ⟨v,⟨hv, fun n h1 h2 => (blk n h1 h2).trans
      (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))⟩,er.trans
        (mul_le_mul_of_nonneg_right le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))))⟩
  obtain ⟨w,st,g⟩ := fromEdits ar fac b x hb h
  refine ⟨w,st,fun t h' => ?_⟩
  rw [show t = (x ⟨t,h'⟩ : ℂ) from hx ⟨t,h'⟩]
  exact g ⟨t,h'⟩

theorem linear_disjoint (ar : Arithmetic F) (fac : Factors) :
    F.LinearDisjoint (adjoin ℚ (generators LinearWord)) := by
  apply Frame.disjoint
  intro T ht
  have gen (i : T) : ∃ x : ℝ, i.val = x ∧ ∃ b, 2 ≤ b ∧ LinearWord b x := ht i.property
  choose x hx b hb e using gen
  unfold LinearWord at e
  choose c hc he using e
  obtain ⟨D,hD⟩ := (Set.finite_range c).bddAbove
  have h : CommonBlocks b x := by
    refine ⟨D+1,by omega, fun N => ⟨N+1, N*(N+1),by omega,le_rfl,fun i => ?_⟩⟩
    exact (he i _ _ (by omega)).trans
      (Nat.mul_le_mul_right _ ((hD (Set.mem_range_self i)).trans (Nat.le_succ D)))
  obtain ⟨w,st,g⟩ := fromBlocks ar fac b x hb h
  refine ⟨w,st,fun t h' => ?_⟩
  rw [show t = (x ⟨t,h'⟩ : ℂ) from hx ⟨t,h'⟩]
  exact g ⟨t,h'⟩
end CurveDigits
