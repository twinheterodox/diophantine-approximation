module
public import EBlocks.Evaluation
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {m : ℕ} {B T : ℝ}
  {G : Matrix ι ι ℤ} {a : ι → ℕ} {β : ι → ℝ}

/-- Rational span of the integral evaluations with derivative index at most t. -/
def evalSpan (G : Matrix ι ι ℤ) (a : ι → ℕ) (β : ι → ℝ) (m : ℕ) (B : ℝ) (t : ℤ) :=
  span ℚ {v | ∃ x, Allowed G a β m B x ∧ ∃ d : ℕ, (d:ℤ) ≤ t ∧
    v = fun i => (columnAt a x d i:ℚ)}

/-- The two conclusions of Lemma 8 for the span of short integral solutions. -/
def Multiplicity (G : Matrix ι ι ℤ) (a : ι → ℕ) (β : ι → ℝ) (m : ℕ) (B : ℝ) : Prop :=
  let V := smallKernel G a β m B
  let R := splitHull a V
  let e := (m:ℤ)*gain G β R - finrank ℚ V + 2*(Fintype.card ι:ℤ)^2
  0 ≤ e ∧ R ≤ evalSpan G a β m B ((Fintype.card ι:ℤ) + e)

theorem from_multiplicity (h : PadeData G a β B T)
    (hdet : ∀ m, 64*Fintype.card ι^2 ≤ m → Multiplicity G a β m B) :
    PadeConclusion G a β B T := by
  obtain ⟨S,hs,_⟩ := unique_best h
  have hrec (m : ℕ) (hm : 64*Fintype.card ι^2 ≤ m) :
      splitHull a (smallKernel G a β m B) = S ∧
      splitHull a (smallKernel G a β m B) ≤ evalSpan G a β m B m := by
    obtain ⟨h₁,h₂⟩ := hdet m hm
    obtain ⟨he,ht⟩ := hull_recovery h hs hm (by linarith)
    refine ⟨he,h₂.trans (span_mono ?_)⟩
    rintro _ ⟨x,hx,d,hd,rfl⟩
    exact ⟨x,hx,d,by omega,rfl⟩
  refine ⟨S,hs.1,?_,?_⟩
  · obtain ⟨m,hm,hsmall⟩ := small_evaluations h
    obtain ⟨he,hv⟩ := hrec m hm
    rw [← he]
    apply hv.trans
    apply span_mono
    rintro _ ⟨x,hx,d,hd,rfl⟩
    exact ⟨_,hsmall x hx d (by exact_mod_cast hd),rfl⟩
  · rw [← (hrec _ le_rfl).1]
    exact short_column h hs

def BadMultiplicity : Prop :=
  ∃ (k r : ℕ) (G : Matrix (Fin k × Fin r) (Fin k × Fin r) ℤ) (β : Fin k × Fin r → ℝ)
    (B T : ℝ) (m : ℕ), PadeData G (fun i => i.1.val) β B T ∧
      64*Fintype.card (Fin k × Fin r)^2 ≤ m ∧ ¬ Multiplicity G (fun i => i.1.val) β m B

theorem multiplicity_reduction (h : BadBox) : BadMultiplicity := by
  obtain ⟨k,r,G,β,B,T,hp,hq⟩ := dual_reduction h
  by_contra hx
  apply hq (from_multiplicity hp ?_)
  intro m hm
  exact of_not_not (fun hn => hx ⟨k,r,G,β,B,T,m,hp,hm,hn⟩)

end EBlocks
