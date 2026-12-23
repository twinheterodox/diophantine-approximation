module
public import EBlocks.FullSpan
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] {M : ℕ}
  {a : ι → ℕ} {V : Submodule ℚ (Fin M × ι → ℚ)}
  {H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)}

def stages (a : ι → ℕ) (V : Submodule ℚ (Fin M × ι → ℚ))
    (H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)) (n : ℕ) :=
  {p | ∃ x ∈ V, ∃ d : ℕ, d < n ∧ p = polyCol H ((stepQ M a ^ d) x)}

def stageSpan (a : ι → ℕ) (V : Submodule ℚ (Fin M × ι → ℚ))
    (H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)) (n : ℕ) :=
  span Fr (extendP ρ '' stages a V H n)

theorem stationary (hh : Function.Bijective (H.comp (splitHull a V).subtype))
    (n : ℕ) (hs : stageSpan a V H (n+1) ≤ stageSpan a V H n) : stageSpan a V H n = ⊤ := by
  obtain ⟨A,hA⟩ := induced a hh
  have he (x) (hx : x ∈ V) (j : ℕ) :
      connection (A.map C) (polyCol H ((stepQ M a ^ j) x)) = polyCol H ((stepQ M a ^ (j+1)) x) := by
    rw [pow_succ',mul_apply_eq_comp,polyCol_step H a hA (powers_in hx _)]
    rfl
  have hstable : ∀ p ∈ stages a V H n,
      extendP ρ (connection (A.map C) p) ∈ stageSpan a V H n := by
    rintro _ ⟨x,hx,j,hj,rfl⟩
    rw [he _ hx]
    exact hs (subset_span ⟨_,⟨x,hx,j+1,by omega,rfl⟩,rfl⟩)
  apply all_iterates hh
  intro x hx j
  induction j with
  | zero => exact hs (subset_span ⟨_,⟨x,hx,0,by omega,rfl⟩,rfl⟩)
  | succ j ih =>
    rw [← he x hx]
    exact conn_stable _ _ hstable _ ih

theorem finite_order (hh : Function.Bijective (H.comp (splitHull a V).subtype)) :
    stageSpan a V H (Fintype.card ι) = ⊤ := by
  have hl (n : ℕ) : stageSpan a V H n ≤ stageSpan a V H (n+1) := by
    apply span_mono
    apply Set.image_mono
    rintro _ ⟨x,hx,d,hd,rfl⟩
    exact ⟨x,hx,d,by omega,rfl⟩
  have h (n : ℕ) : stageSpan a V H n = ⊤ ∨ n ≤ finrank Fr (stageSpan a V H n) := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      by_cases hs : stageSpan a V H (n+1) ≤ stageSpan a V H n
      · exact Or.inl (top_unique (by rw [← stationary hh n hs]; exact hl n))
      · have ht := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (hl n) hs)
        exact Or.inr (lt_of_le_of_lt (ih.resolve_left (fun he => hs (by rw [he]; exact le_top))) ht)
  rcases h (Fintype.card ι) with he|he
  · exact he
  apply eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) (le_trans ?_ he)
  rw [finrank_pi]
  have hdim := (LinearEquiv.ofBijective _ hh).finrank_eq
  rw [← finrank_pi ℚ (ι := ρ),← hdim]
  exact (Submodule.finrank_le _).trans_eq (finrank_pi ℚ)

end EBlocks
