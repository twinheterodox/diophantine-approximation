module
public import EBlocks.Orbit
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module Submodule
open scoped Classical

variable {α V : Type} [LinearOrder α] [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

def space (v : α → V) (S : Finset α) := span ℚ (v '' ↑S)
def earlier (S : Finset α) (x : α) := S.filter fun y => y < x

def kept (v : α → V) (S : Finset α) :=
  S.filter fun x => v x ∉ space v (earlier S x)

variable {S T : Finset α} {v : α → V}

omit [FiniteDimensional ℚ V] in
theorem kept_subset (v : α → V) (h : T ⊆ S) {x : α} (hx : x ∈ kept v S)
    (ht : x ∈ T) : x ∈ kept v T := by
  exact mem_filter.mpr ⟨ht,fun he => (mem_filter.mp hx).2
    (span_mono (Set.image_mono (show ↑(earlier T x) ⊆ (↑(earlier S x) : Set α) from
      filter_subset_filter _ h)) he)⟩

theorem kept_card (v : α → V) (S : Finset α) :
    (kept v S).card = finrank ℚ (space v S) := by
  induction S using Finset.induction_on_max with
  | empty =>
    unfold kept space
    rw [filter_empty,card_empty,coe_empty,Set.image_empty,span_empty,finrank_bot]
  | insert a S ha ih =>
    have he (x : α) (hx : x ≤ a) : earlier (insert a S) x = earlier S x := by
      unfold earlier
      rw [filter_insert,ite_eq_right (not_lt.mpr hx)]
    have he' : earlier S a = S := filter_true_of_mem ha
    have hold : S.filter (fun x => v x ∉ space v (earlier (insert a S) x)) = kept v S := by
      apply filter_congr
      intro x hx
      rw [he x (ha x hx).le]
    have hn : a ∉ kept v S := fun h => lt_irrefl _ (ha _ (mem_filter.mp h).1)
    have hem : space v (insert a S) = space v S ⊔ span ℚ {v a} := by
      rw [space,coe_insert,Set.image_insert_eq,span_insert,sup_comm]
      rfl
    rw [kept,filter_insert,hold,he a le_rfl,he',hem]
    split
    · rename_i hh
      rw [card_insert_of_notMem hn,ih,finrank_sup_span_singleton hh]
    · rename_i hh
      rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr (not_not.mp hh)),ih]

omit [FiniteDimensional ℚ V] in
theorem predecessor {x y : α} (hx : x ∈ kept v S) (hy : y ∈ S) (f : V →ₗ[ℚ] V)
    (he : f (v y) = v x)
    (hf : ∀ z ∈ earlier S y, ∃ t ∈ earlier S x, f (v z) = v t) : y ∈ kept v S := by
  have hle : space v (earlier S y) ≤ (space v (earlier S x)).comap f := by
    apply span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨t,ht,et⟩ := hf z hz
    exact mem_comap.mpr (subset_span ⟨t,ht,et.symm⟩)
  exact mem_filter.mpr ⟨hy,fun hy' => (mem_filter.mp hx).2
    (he ▸ (mem_comap.mp (hle hy')) : v x ∈ space v (earlier S x))⟩

end EBlocks
