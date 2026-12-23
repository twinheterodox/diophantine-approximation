module
public import EBlocks.IntegralResult
public import Mathlib.RingTheory.Polynomial.GaussLemma
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Real
open scoped Classical

def evalAtE : ℚ[X] →+* ℝ := (aeval (exp 1) : ℚ[X] →ₐ[ℚ] ℝ).toRingHom

def spec (P : ℚ[X][X]) : ℝ[X] := P.map evalAtE

theorem evalAtE_inj : Function.Injective evalAtE := by
  exact transcendental_iff_injective.mp e_transcendental

theorem fract_trans {ξ : ℝ} (hx : Transcendental ℚ ξ) : Transcendental ℚ (Int.fract ξ) := by
  intro h
  apply hx
  simpa only [Int.fract, sub_add_cancel] using h.add (isAlgebraic_intCast ⌊ξ⌋)

variable {P : ℚ[X][X]} {θ : ℝ}

theorem spec_degree (hp : P ≠ 0) (hz : (spec P).IsRoot θ) : 1 ≤ P.natDegree := by
  rw [spec, IsRoot, eval_map] at hz
  exact natDegree_pos_of_eval₂_root hp evalAtE hz (fun _ h => evalAtE_inj (h.trans (map_zero _).symm))

theorem spec_roots (hp : Irreducible P) (hx : Transcendental ℚ θ)
    (hz : (spec P).IsRoot θ) (z : ℂ)
    (hz' : ((spec P).map (algebraMap ℝ ℂ)).IsRoot z) : Transcendental ℚ z := by
  rintro ⟨q,hq,hqz⟩
  let K := FractionRing ℚ[X]
  let i := algebraMap ℚ[X] K
  let F : K →+* ℝ := IsFractionRing.lift evalAtE_inj
  have hFi : F.comp i = evalAtE := by
    apply RingHom.ext; intro a
    exact IsFractionRing.lift_algebraMap evalAtE_inj a
  have hP : Irreducible (P.map i) :=
    ((hp.isPrimitive (Nat.ne_of_gt (spec_degree hp.ne_zero hz))).irreducible_iff_irreducible_map_fraction_map).mp hp
  let Q := q.map (algebraMap ℚ K)
  have hq' : Q.map F = q.map (algebraMap ℚ ℝ) := by
    unfold Q
    rw [Polynomial.map_map, Subsingleton.elim (F.comp (algebraMap ℚ K)) (algebraMap ℚ ℝ)]
  have hp' : (P.map i).map F = spec P := by rw [Polynomial.map_map,hFi]; rfl
  have hnd : ¬ P.map i ∣ Q := by
    intro hd
    have hd' := map_dvd (mapRingHom F) hd
    change (P.map i).map F ∣ Q.map F at hd'
    rw [hp',hq'] at hd'
    apply hx
    refine ⟨q,hq,?_⟩
    rw [aeval_def, ← eval_map]
    exact hz.dvd hd'
  have hc := (hP.coprime_iff_not_dvd.mpr hnd).map (mapRingHom F)
  change IsCoprime ((P.map i).map F) (Q.map F) at hc
  rw [hp',hq'] at hc
  have hc' := (hc.map (mapRingHom (algebraMap ℝ ℂ))).map (evalRingHom z)
  change IsCoprime (eval z ((spec P).map (algebraMap ℝ ℂ)))
    (eval z ((q.map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ))) at hc'
  rw [IsRoot] at hz'
  rw [hz', Polynomial.map_map, Subsingleton.elim ((algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ))
    (algebraMap ℚ ℂ), eval_map, ← aeval_def, hqz] at hc'
  exact not_isCoprime_zero_zero hc'

end EBlocks
