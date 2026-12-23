module
public import EBlocks.Selection
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module Submodule Real
open scoped Classical

variable {R D : Type} [Fintype R] {W B : ℕ} {h : ℕ → ℝ}

theorem precision_basis (a : D → R → ℝ) (s : D → ℕ)
    (hw : ∀ i, s i ≤ W) (ha : span ℝ (Set.range a) = ⊤)
    (hs : ∀ j, 1 ≤ j → j ≤ W → (Fintype.card R:ℝ) - 0.251*h j ≤
      finrank ℝ (span ℝ (a '' {i | j ≤ s i})))
    (hc : DecreasingSteps h W) (hz : h 0 = 0)
    (hb : 3*B = W) (hl : 10000 ≤ W) (hr : h B = Fintype.card R) :
    ∃ f : R → D, LinearIndependent ℝ (fun i => a (f i)) ∧
      ∑ i, β W (s (f i)) ≤ -(Fintype.card R:ℝ)/128 := by
  obtain ⟨f,hf,he⟩ := select_rows a s W ha
  refine ⟨f,hf,?_⟩
  have hs' (k : ℕ) (hk : k < W) :
      ((univ : Finset R).card:ℝ) - 0.251*h (k+1) ≤
        (univ.filter fun i => k < s (f i)).card := by
    rw [card_univ]
    have := hs (k+1) (by omega) hk
    rw [he _ hk] at this
    exact this
  rw [← card_univ]
  exact negative_mean (s := fun i => s (f i)) (fun i _ => hw _) hs' hc hz hb hl
    (hr.trans (by rw [card_univ]))

variable {α γ m : Type} [Fintype α] [Fintype γ] [Fintype m]
  {j k : ℕ} {H T : ℝ}

theorem level_supply {v : Labels α γ W j k → ℝ} (s : ℕ)
    (q : ((_ → ℚ) ⧸ relations v T H) →ₗ[ℚ] (m → ℚ))
    (hq : Function.Surjective q) (hk : high (coordinate v T H) s ≤ LinearMap.ker q)
    (A : Matrix m (reduced α γ W j k s) ℚ) (C : (R → ℝ) →ₗ[ℝ] (m → ℝ))
    (a : D → R → ℝ) (p : D → ℕ)
    (hs : available A (leading (coordinate v T H) s q) (exp 1) C ≤
      span ℝ (a '' {i | s ≤ p i}))
    (hcap : 749 * finrank ℚ (level (coordinate v T H) s) ≤
      1000 * finrank ℚ (space (coordinate v T H) (reduced α γ W j k s))) :
    (Fintype.card R:ℝ) - 0.251 * profile v T H s ≤
      finrank ℝ (span ℝ (a '' {i | s ≤ p i})) := by
  have hc := high_cost _ _ q (coordinate_span v T H) hq hk
  have hb := available_bound A _ e_transcendental C hc
  have hm := Submodule.finrank_mono hs
  have hnum : 1000 * Fintype.card R ≤ 1000 * finrank ℝ (span ℝ (a '' {i | s ≤ p i})) +
      251 * finrank ℚ (level (coordinate v T H) s) := by omega
  have hreal : 1000 * (Fintype.card R:ℝ) ≤ 1000 * (finrank ℝ (span ℝ (a '' {i | s ≤ p i})):ℝ) +
      251 * profile v T H s := by unfold profile; exact_mod_cast hnum
  linarith

end EBlocks
