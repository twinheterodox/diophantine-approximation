module
public import EBlocks.High
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module Submodule
open scoped Classical

variable {α V K : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Descend from the strongest equations, extending only by members of
the supplied family. No further matrix of combinations is required. -/
theorem simultaneous (K : Type) [Field K] {Y : Type} [AddCommGroup Y] [Module K Y]
    (a : α → Y) (s : α → ℕ) (W : ℕ) :
    ∃ I : Set α, LinearIndepOn K a I ∧ ∀ j ≤ W,
      span K (a '' {i | j ≤ s i}) = span K (a '' (I ∩ {i | j ≤ s i})) := by
  let S (j : ℕ) := {i | j ≤ s i}
  have step (k : ℕ) (hk : k ≤ W+1) :
      ∃ I : Set α, I ⊆ S k ∧ LinearIndepOn K a I ∧ ∀ j, k ≤ j → j ≤ W →
        span K (a '' S j) ≤ span K (a '' (I ∩ S j)) := by
    induction hk using Nat.decreasingInduction with
    | self => exact ⟨∅,Set.empty_subset _,linearIndependent_empty_type,fun _ h₁ h₂ => by omega⟩
    | of_succ k _ ih =>
      obtain ⟨I,hI,hi,hg⟩ := ih
      have hsub : I ⊆ S k := fun i h => Nat.le_of_succ_le (hI h)
      obtain ⟨J,hJ,hIJ,hspan,hind⟩ := exists_linearIndepOn_extension hi hsub
      refine ⟨J,hJ,hind,?_⟩
      intro j hj hw
      rcases eq_or_lt_of_le hj with rfl|hl
      · rw [Set.inter_eq_self_of_subset_left hJ]
        exact span_le.mpr hspan
      · exact (hg j hl hw).trans (span_mono (Set.image_mono (Set.inter_subset_inter_left _ hIJ)))
  obtain ⟨I,_,hi,hI⟩ := step 0 (Nat.zero_le _)
  exact ⟨I,hi,fun j hj => le_antisymm (hI j (Nat.zero_le _) hj)
    (span_mono (Set.image_mono Set.inter_subset_right))⟩

variable {R : Type} [Fintype R]

theorem select_rows (a : α → R → K) (s : α → ℕ) (W : ℕ)
    (ha : span K (Set.range a) = ⊤) :
    ∃ f : R → α, LinearIndependent K (fun i => a (f i)) ∧ ∀ j ≤ W,
      finrank K (span K (a '' {i | j ≤ s i})) = (univ.filter (fun i => j ≤ s (f i))).card := by
  obtain ⟨I,hi,hg⟩ := simultaneous K a s W
  let : Finite I := hi.linearIndependent.finite_of_isNoetherian
  let : Fintype I := Fintype.ofFinite I
  have hI : Fintype.card I = Fintype.card R := by
    have ht := hg 0 (Nat.zero_le _)
    simp only [Nat.zero_le,Set.ofPred_true,Set.image_univ,Set.inter_univ,ha] at ht
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi.linearIndependent, Set.finrank,
      ← Set.image_eq_range,← ht,finrank_top,finrank_pi]
  let e := Fintype.equivOfCardEq hI.symm
  let f : R → α := fun i => e i
  have hf : LinearIndependent K (fun i => a (f i)) := hi.linearIndependent.comp e e.injective
  refine ⟨f,hf,fun j hj => ?_⟩
  let U := univ.filter (fun i => j ≤ s (f i))
  have he : a '' (I ∩ {i | j ≤ s i}) = Set.range (fun i : U => a (f i)) := by
    ext x
    constructor
    · rintro ⟨v,⟨hv,h⟩,rfl⟩
      obtain ⟨i,hi⟩ := e.surjective ⟨v,hv⟩
      have heq : f i = v := congrArg Subtype.val hi
      exact ⟨⟨i,mem_filter.mpr ⟨mem_univ _,heq.symm ▸ h⟩⟩,congrArg a heq⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨(e i).property,(mem_filter.mp i.property).2⟩,rfl⟩
  have hu : LinearIndependent K (fun i : U => a (f i)) :=
    hf.comp (fun i : U => i.val) Subtype.val_injective
  rw [hg j hj,he,← Set.finrank,← linearIndependent_iff_card_eq_finrank_span.mp hu,Fintype.card_coe]

end EBlocks
