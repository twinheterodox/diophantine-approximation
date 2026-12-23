module
public import EBlocks.DigitColumns
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module Submodule Real
open scoped Classical

variable {W B j k b r h P : ℕ} {S : Finset ℕ} {w : ℕ → ℕ}

theorem digit_den (hb : 2 ≤ b) (hr : 0 < r) (ht : Tiles P h S w)
    (u : Labels (pieces b S w) (residues r S) W j k) (hu : u.1.val < B) :
    Den b (h*j+r*(k+B)) (digitEntry b r W j k S w u) ∧ |digitEntry b r W j k S w u| ≤ 1 := by
  obtain ⟨hy,hx⟩ := entry_unit (r := r) (S := S) (w := w) hb
  constructor
  · rw [digitEntry,monoValue,Nat.mul_add r,mul_comm (_ ^ _),mul_assoc]
    refine (Den.prod _ _ _ ?_ u.2.1.property).mul ((Den.prod _ _ _ ?_ u.2.2.property).mul
      (((shift_den hb le_rfl).pow u.1.val).pad (Nat.mul_le_mul_left r hu.le)))
    · intro i _
      obtain ⟨x,hx',he⟩ := mem_image.mp i.property
      rw [← he]
      exact word_den hb ht _ hx'
    · intro i _
      obtain ⟨x,_,he⟩ := mem_image.mp i.property
      rw [← he]
      exact shift_den hb (Nat.mod_lt x hr).le
  · apply (mono_bound (shift b r) _ _ u hy hx).trans
    rw [abs_of_nonneg (shift_unit hb r).1]
    exact pow_le_one₀ (shift_unit hb r).1 (shift_unit hb r).2

variable {α γ : Type} [Fintype α] [Fintype γ]

theorem low_basis (v : Labels α γ W j k → ℝ) (T H : ℝ) (B : ℕ) :
    ∃ m ≤ Fintype.card (Labels α γ W j k), ∃ μ : Fin m ↪ Labels α γ W j k,
      profile v T H B = (m:ℝ) ∧ (∀ i, (μ i).1.val < B) ∧
      LinearIndependent ℚ (fun i => coordinate v T H (μ i)) := by
  let I := Labels α γ W j k
  let U := {u : I | u.1.val < B}
  let a := coordinate v T H
  have h : LinearIndepOn ℚ a ∅ := linearIndependent_empty_type
  obtain ⟨s,hs,_,hm,hi⟩ := exists_linearIndepOn_extension h (Set.empty_subset U)
  let e := (Fintype.equivFin s).symm
  let μ : Fin (Fintype.card s) ↪ I := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨_,Fintype.card_subtype_le _,μ,?_,fun i => hs (e i).property,hi.linearIndependent.comp e e.injective⟩
  have he : span ℚ (a '' U) = span ℚ (a '' s) := le_antisymm
    (span_le.mpr hm) (span_mono (Set.image_mono hs))
  rw [Set.image_eq_range a s] at he
  change (finrank ℚ (span ℚ (a '' U)):ℝ) = _
  rw [he,← Set.finrank,← linearIndependent_iff_card_eq_finrank_span.mp hi.linearIndependent]

end EBlocks
