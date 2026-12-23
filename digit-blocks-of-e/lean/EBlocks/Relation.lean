module
public import EBlocks.Specialize
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Real
open scoped Classical IntermediateField.algebraAdjoinAdjoin

theorem irreducible_relation (θ : ℝ) (P : ℚ[X][X]) (hp : P ≠ 0) (hz : (spec P).IsRoot θ) :
    ∃ Q : ℚ[X][X], Irreducible Q ∧ (spec Q).IsRoot θ := by
  let f := eval₂RingHom evalAtE θ
  rw [spec, IsRoot, eval_map] at hz
  change f P = 0 at hz
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact False.elim (hp rfl)
  | unit u hu => exact False.elim ((hu.map f).ne_zero hz)
  | mul a i ha hi ih =>
    rw [map_mul, mul_eq_zero] at hz
    rcases hz with h | h
    · refine ⟨i,hi,?_⟩
      rw [spec, IsRoot, eval_map]
      exact h
    · exact ih ha h

theorem exists_relation {ξ : ℝ}
    (hx : IsAlgebraic (IntermediateField.adjoin ℚ {exp 1}) ξ) :
    ∃ P : ℚ[X][X], Irreducible P ∧ (spec P).IsRoot (Int.fract ξ) := by
  let A := Algebra.adjoin ℚ {exp 1}
  let K := IntermediateField.adjoin ℚ {exp 1}
  have ha : IsAlgebraic A (Int.fract ξ) :=
    (IsFractionRing.isAlgebraic_iff A K ℝ).mpr (hx.sub (isAlgebraic_intCast ⌊ξ⌋))
  obtain ⟨p,hp,hz⟩ := ha
  let f : ℚ[X] →+* A := (aeval (exp 1) : ℚ[X] →ₐ[ℚ] ℝ).codRestrict A
    (fun q => by unfold A; rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨q,rfl⟩) |>.toRingHom
  have hf : Function.Surjective f := by
    intro t
    have ht := t.property
    change (t:ℝ) ∈ Algebra.adjoin ℚ {exp 1} at ht
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ht
    obtain ⟨q,hq⟩ := ht
    exact ⟨q, Subtype.ext hq⟩
  obtain ⟨P,rfl⟩ := Polynomial.map_surjective f hf p
  apply irreducible_relation _ P (fun h => hp (by rw [h,Polynomial.map_zero]))
  rw [aeval_def,eval₂_map] at hz
  rw [spec,IsRoot,eval_map]
  exact hz

end EBlocks
