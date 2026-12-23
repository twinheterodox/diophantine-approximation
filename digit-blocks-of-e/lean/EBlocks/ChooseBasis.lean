module
public import EBlocks.DegreeSaving
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] {M : ℕ}
  {a : ι → ℕ} {V : Submodule ℚ (Fin M × ι → ℚ)}
  {H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)}

theorem basis_bound (hu : 0 < Fintype.card ι)
    (hh : Function.Bijective (H.comp (splitHull a V).subtype)) :
    BasisBound a V H := by
  let P (x : Fin M × ι → ℚ) (n : ℕ) := polyCol H ((stepQ M a ^ n) x)
  let α := {p : (Fin M × ι → ℚ) × ℕ × ℕ // p.1 ∈ V ∧ p.2.1 < Fintype.card ι ∧
    p.2.2 ≤ M ∧ ∀ i, (P p.1 p.2.1 i).natDegree ≤ p.2.2}
  let v (i : α) := extendP ρ (P i.val.1 i.val.2.1)
  let d (i : α) := i.val.2.2
  have hv : span Fr (Set.range v) = ⊤ := by
    apply top_unique
    rw [← finite_order hh]
    apply span_mono
    rintro _ ⟨_,⟨x,hx,n,hn,rfl⟩,rfl⟩
    exact ⟨⟨(x,n,M),hx,hn,le_rfl,fun i => poly_degree M (fun q h => by omega) i⟩,rfl⟩
  let b (q : Fin M) := finrank ℚ (LinearMap.range (leadMap V H q))
  have hb (q : Fin M) : b q ≤ finrank Fr (span Fr (v '' {i | M-q.val ≤ M-d i})) := by
    apply lead_le
    intro x hx
    let j : α := ⟨(x,0,q.val),hx.1,hu,q.isLt.le,fun i => poly_degree q.val hx.2 i⟩
    exact subset_span ⟨j,show M-q.val ≤ M-q.val from le_rfl,rfl⟩
  obtain ⟨f,hf,hs⟩ := select_degree v d (fun i => i.property.2.2.1) hv b hb
  let x (j : ρ) := (f j).val.1
  let n (j : ρ) := (f j).val.2.1
  let A := Matrix.of fun i j => P (x j) (n j) i
  refine ⟨x,n,fun j => (f j).property.1,fun j => (f j).property.2.1,
    (extend_det A).mp hf,?_⟩
  have he := det_degree A (fun j => d (f j)) (fun i j => (f j).property.2.2.2 i)
  have hs' : ∑ q, b q = finrank ℚ V := lead_sum hh
  rw [hs'] at hs
  exact (Nat.add_le_add_right he _).trans hs

end EBlocks
