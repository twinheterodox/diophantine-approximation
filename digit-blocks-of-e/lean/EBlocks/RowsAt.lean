module
public import EBlocks.Chain
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {α γ R : Type} [Fintype α] [Fintype γ] [Fintype R] {W B j k N : ℕ} {T H : ℝ}

variable {ι : Type} [Fintype ι]

theorem padded_plateau (v : ι → ℝ) (T : ℝ) (N r : ℕ) (hN : Fintype.card ι ≤ N) (hn : 1 ≤ N) :
    ∃ i ≤ N, relations v T (heightAt N r i) =
      relations v T ((N:ℝ)^r * heightAt N r i) := by
  let I := fun i => relations v T (heightAt N r i)
  have he (i : ℕ) : heightAt N r (i+1) = (N:ℝ)^r * heightAt N r i := by
    unfold heightAt
    rw [Nat.mul_add,Nat.mul_one,pow_add,mul_comm]
  by_contra! h
  have grow (i : ℕ) (hi : i ≤ N) : I i < I (i+1) := by
    refine lt_of_le_of_ne (relations_mono v T ?_) ?_
    · exact pow_le_pow_right₀ (by exact_mod_cast hn) (Nat.mul_le_mul_left r (by omega))
    · unfold I
      rw [he]
      exact h i hi
  have low (i : ℕ) (hi : i ≤ N+1) : i ≤ finrank ℚ (I i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (Submodule.finrank_lt_finrank_of_lt (grow i (by omega))))
  have top := (I (N+1)).finrank_le
  rw [finrank_pi] at top
  have := low (N+1) le_rfl
  omega

theorem rows_at {v : Labels α γ W j k → ℝ} (μ : R → Labels α γ W j k)
    (ht : 0 ≤ T) (hb : 3*B = W) (hl : 10000 ≤ W)
    (hc : DecreasingSteps (profile v T H) W) (hz : profile v T H 0 = 0)
    (hr : profile v T H B = Fintype.card R)
    (hu : ∀ s ≤ W, (s:ℝ)*T/W ≤ T → (Fintype.card R:ℝ) - 0.251 * profile v T H s ≤
      finrank ℝ (span ℝ (boundedRows v μ N H ((s:ℝ)*T/W)))) :
    ∃ F s, RowData (v ∘ μ) N W H T F s := by
  let D := {d : ℕ × (R → ℝ) | d.1 ≤ W ∧ d.2 ∈ boundedRows v μ N H ((d.1:ℝ)*T/W)}
  let a : D → R → ℝ := fun d => d.val.2
  let p : D → ℕ := fun d => d.val.1
  have hw (d : D) : p d ≤ W := d.property.1
  have hs (s : ℕ) (hs : s ≤ W) : (Fintype.card R:ℝ) - 0.251 * profile v T H s ≤
      finrank ℝ (span ℝ (a '' {d | s ≤ p d})) := by
    have hd : (s:ℝ)*T/W ≤ T := by
      rw [div_le_iff₀ (by exact_mod_cast (show 0 < W by omega) : (0:ℝ) < W),mul_comm T]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ht
    apply (hu s hs hd).trans
    apply Nat.cast_le.mpr
    apply Submodule.finrank_mono
    apply span_mono
    intro x hx
    exact ⟨⟨(s,x),hs,hx⟩,Nat.le_refl s,rfl⟩
  have ha : span ℝ (Set.range a) = ⊤ := by
    have hz' := hs 0 (Nat.zero_le W)
    rw [hz,mul_zero,sub_zero] at hz'
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [finrank_pi]
    exact (Nat.cast_le.mp hz').trans (Submodule.finrank_mono
      (span_mono (Set.image_subset_range _ _)))
  obtain ⟨f,hf,he⟩ := precision_basis a p hw ha (fun s _ => hs s) hc hz hb hl hr
  have hpoly (i : R) : ∃ g : R → ℤ[X], (∀ l, a (f i) l = atE (g l)) ∧
      ∀ l, CoeffBound (g l) N (exp ((N:ℝ)^2*H)) := (f i).property.2.2
  choose g hg hg' using hpoly
  let F : Matrix R R ℤ[X] := Matrix.of g
  have hi' : LinearIndependent ℝ (F.map atE).row := by
    have hu' : (F.map atE).row = fun i => a (f i) := funext fun i => funext fun l => (hg i l).symm
    rwa [hu']
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hi')
  refine ⟨F,p ∘ f,?_,hg',fun i => hw _,he,?_⟩
  · intro he'
    apply hdet.ne_zero
    change (atE.mapMatrix F).det = 0
    rw [← RingHom.map_det,he',map_zero]
  · intro i
    change |∑ l, atE (g i l) * v (μ l)| ≤ _
    simp_rw [← hg]
    exact (f i).property.2.1

end EBlocks
