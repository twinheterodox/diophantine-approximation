module
public import EBlocks.Equation
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι κ R : Type} [Fintype ι] [Fintype κ] [Fintype R] {N : ℕ} {H D : ℝ}

theorem projects_rows {v : ι → ℝ} (μ : R → ι) {c a : κ → ι → ℤ}
    (ha : ∀ j, Acceptable v N H D (c j) (a j)) (hn : 100 ≤ N) (hh : 1 ≤ H)
    (hk : Fintype.card κ ≤ N) (hi : Fintype.card ι ≤ N) :
    available (rationalCols a) (rationalCols c) (exp 1) (leftSide μ).mulVecLin ≤
      span ℝ (boundedRows v μ N H D) := by
  let p : (R ⊕ κ → ℝ) →ₗ[ℝ] (R → ℝ) :=
    { toFun := fun x => x ∘ Sum.inl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let A := system μ c a
  have hsub : LinearMap.ker (A.map atE).mulVecLin ≤ (span ℝ (boundedRows v μ N H D)).comap p := by
    rw [← affine_kernel atE hn hh hi _ (system_size μ ha)]
    apply span_le.mpr
    intro x hx
    exact subset_span (evaluate_system μ ha hn hh hk hx)
  intro x hx
  obtain ⟨y,hy⟩ := hx
  have h : Sum.elim x y ∈ LinearMap.ker (A.map atE).mulVecLin := by
    rw [LinearMap.mem_ker,mulVecLin_apply,system_eq]
    exact hy.symm
  exact hsub h

theorem row_supply (v : ι → ℝ) (μ : R → ι)
    (hn : 100 ≤ N) (hh : 1 ≤ H) (hi : Fintype.card ι ≤ N) {h h' : ℕ}
    (hs : Fintype.card ι + h' ≤ finrank ℚ (admissible v N H D) + h) :
    Fintype.card R + h' ≤ finrank ℝ (span ℝ (boundedRows v μ N H D)) + h := by
  obtain ⟨m,hm,c,a,ha,hc⟩ := admissible_basis v N H D
  rw [← hc] at hs
  have hk := (Fintype.card_fin m).le.trans (hm.trans hi)
  have hw := projects_rows μ ha hn hh hk hi
  exact (available_bound (rationalCols a) _ e_transcendental (leftSide μ).mulVecLin hs).trans
    (Nat.add_le_add_right (Submodule.finrank_mono hw) _)

variable {α γ : Type} [Fintype α] [Fintype γ] {W j k : ℕ} {T : ℝ}

theorem supply_at {v : Labels α γ W j k → ℝ} (μ : R → Labels α γ W j k)
    (hn : 100 ≤ N) (hh : 1 ≤ H) (hi : Fintype.card (Labels α γ W j k) ≤ N)
    (s : ℕ) (hd : D ≤ T)
    (hu : ∀ u : Labels α γ W j k, s ≤ u.1.val → Pi.single u 1 ∈ admissible v N H D)
    (hr : ∀ u ∈ reduced α γ W j k s, Pi.single u 1 ∈ admissible v N H D)
    (hcap : 749 * finrank ℚ (level (coordinate v T H) s) ≤
      1000 * finrank ℚ (space (coordinate v T H) (reduced α γ W j k s))) :
    (Fintype.card R:ℝ) - 0.251 * profile v T H s ≤
      finrank ℝ (span ℝ (boundedRows v μ N H D)) := by
  have hs := leading_dimension s _ (covers_relations hd) hu hr
  have hb := row_supply v μ hn hh hi hs
  have hnum : 1000 * Fintype.card R ≤ 1000 * finrank ℝ (span ℝ (boundedRows v μ N H D)) +
      251 * finrank ℚ (level (coordinate v T H) s) := by omega
  have hreal : 1000 * (Fintype.card R:ℝ) ≤ 1000 * (finrank ℝ (span ℝ (boundedRows v μ N H D)):ℝ) +
      251 * profile v T H s := by unfold profile; exact_mod_cast hnum
  linarith

end EBlocks
