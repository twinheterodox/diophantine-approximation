module
public import EBlocks.RowSupply
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {α γ R : Type} [Fintype α] [Fintype γ] [Fintype R] {W B j k N : ℕ} {T H : ℝ}

def RowData (v : R → ℝ) (N W : ℕ) (H T : ℝ) (F : Matrix R R ℤ[X]) (s : R → ℕ) :=
  F.det ≠ 0 ∧ (∀ i l, CoeffBound (F i l) N (exp ((N:ℝ)^2*H))) ∧
  (∀ i, s i ≤ W) ∧ (∑ i, β W (s i)) ≤ -(Fintype.card R:ℝ)/128 ∧
  ∀ i, |∑ l, atE (F i l) * v l| ≤ exp (3*(N:ℝ)^2*H - (s i:ℝ)*T/W)

theorem independent_rows {v : Labels α γ W j k → ℝ} (μ : R → Labels α γ W j k)
    (hn : 100 ≤ N) (hh : 1 ≤ H) (hi : Fintype.card (Labels α γ W j k) ≤ N)
    (ht : 0 ≤ T) (hb : 3*B = W) (hl : 10000 ≤ W)
    (hc : DecreasingSteps (profile v T H) W) (hz : profile v T H 0 = 0)
    (hr : profile v T H B = Fintype.card R)
    (hu : ∀ s ≤ W, ∀ u : Labels α γ W j k, s ≤ u.1.val →
      Pi.single u 1 ∈ admissible v N H ((s:ℝ)*T/W))
    (hm : ∀ s ≤ W, ∀ u ∈ reduced α γ W j k s,
      Pi.single u 1 ∈ admissible v N H ((s:ℝ)*T/W))
    (hcap : ∀ s, 749 * finrank ℚ (level (coordinate v T H) s) ≤
      1000 * finrank ℚ (space (coordinate v T H) (reduced α γ W j k s))) :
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
    apply (supply_at μ hn hh hi s hd (hu s hs) (hm s hs) (hcap s)).trans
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
