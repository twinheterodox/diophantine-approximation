module
public import EBlocks.Digits
@[expose] public section
noncomputable section
namespace EBlocks
open Finset
open scoped Classical

def window {α : Type} (v : ℕ → α) (n a : ℕ) (i : Fin n) : α := v (a+i.val)

/-- First starts do not depend on the length of the ambient prefix. -/
def Fresh {α : Type} (v : ℕ → α) (n a : ℕ) : Prop :=
  ∀ j, j < a → window v n j ≠ window v n a

def marked {α : Type} (v : ℕ → α) (P L : ℕ) : Finset ℕ :=
  (range P).filter fun z => ∃ i, i+L ≤ P ∧ Fresh v L i ∧ i ≤ z ∧ z < i+L

def complexity (b : ℕ) (x : ℝ) (n : ℕ) : ℕ :=
  (Set.range (window (digit b x) n)).ncard

variable {α : Type} {v : ℕ → α} {L n a i j P : ℕ}

theorem first_exists (v : ℕ → α) (n a : ℕ) :
    ∃ i, i ≤ a ∧ Fresh v n i ∧ window v n i = window v n a := by
  have h : ∃ i, window v n i = window v n a := ⟨a,rfl⟩
  refine ⟨Nat.find h,Nat.find_min' h rfl,?_,Nat.find_spec h⟩
  intro j hj e
  exact Nat.find_min h hj (e.trans (Nat.find_spec h))

theorem Fresh.eq (hi : Fresh v n i) (hj : Fresh v n j)
    (e : window v n i = window v n j) : i = j :=
  le_antisymm (le_of_not_gt fun h => hi j h e.symm) (le_of_not_gt fun h => hj i h e)

theorem Fresh.enlarge (hi : Fresh v L i) (ha : a ≤ i) (hn : i+L ≤ a+n) :
    Fresh v n a := by
  intro j hj e
  apply hi (j+(i-a)) (by omega)
  funext k
  have hh := congrFun e (⟨i-a+k.val,by omega⟩ : Fin n)
  simp only [window] at hh ⊢
  rwa [← Nat.add_assoc,← Nat.add_assoc,Nat.add_sub_of_le ha] at hh

theorem finite_windows {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (n : ℕ) :
    (Set.range (window (digit b x) n)).Finite := by
  have hf := Set.finite_range (fun u : Fin n → Fin b => fun j => (u j).val)
  apply hf.subset
  rintro _ ⟨i,rfl⟩
  exact ⟨fun j => ⟨_,valid hb x (i+j.val)⟩,rfl⟩

theorem blocks_le_range (v : ℕ → α) (P n : ℕ) (hf : (Set.range (window v n)).Finite) :
    blocks v P n ≤ (Set.range (window v n)).ncard := by
  unfold blocks
  rw [← Set.ncard_coe_finset,coe_image]
  exact Set.ncard_le_ncard (Set.image_subset_range _ _) hf

theorem blocks_le_complexity {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (P n : ℕ) :
    blocks (digit b x) P n ≤ complexity b x n :=
  blocks_le_range _ _ _ (finite_windows hb x n)

theorem exists_repeat (v : ℕ → α) (h : blocks v P n < P+1-n) :
    ∃ s, s+n ≤ P ∧ ¬ Fresh v n s := by
  by_contra! he
  change ((range (P+1-n)).image (window v n)).card < _ at h
  rw [card_image_of_injOn,card_range] at h
  · exact lt_irrefl _ h
  intro i hi j hj e
  simp only [mem_coe,mem_range] at hi hj
  exact (he i (by omega)).eq (he j (by omega)) e

/-- The two sides of a repeated window give disjoint translated starts. -/
theorem first_bounds (hL : 1 ≤ L) (h : 2*L ≤ n+1)
    (hr : ∃ s, s+n ≤ P ∧ ¬ Fresh v n s) :
    (marked v P L).card ≤ blocks v P n + 2*(L-1) := by
  obtain ⟨s,hs,hs'⟩ := hr
  let U := marked v P L
  let middle := U.filter (fun z => L-1 ≤ z ∧ z+L ≤ P)
  let shift := fun z : ℕ => if z < s+L-1 then z-(L-1) else z-(n-L)
  have send (z) (hz : z ∈ middle) :
      shift z + n ≤ P ∧ Fresh v n (shift z) ∧
      (if z < s+L-1 then shift z < s else s < shift z) := by
    obtain ⟨hz,hz₁,hz₂⟩ := mem_filter.mp hz
    obtain ⟨_,i,hi,hf,hi₁,hi₂⟩ := mem_filter.mp hz
    have gap : i < s ∨ s+n < i+L := by
      by_contra! h'
      exact hs' (hf.enlarge h'.1 h'.2)
    unfold shift
    split
    · exact ⟨by omega, hf.enlarge (by omega) (by omega), by omega⟩
    · exact ⟨by omega, hf.enlarge (by omega) (by omega), by omega⟩
  have bound : middle.card ≤ blocks v P n := by
    change middle.card ≤ ((range (P+1-n)).image (window v n)).card
    apply card_le_card_of_injOn (fun z => window v n (shift z))
    · intro z hz
      exact mem_image.mpr ⟨_,mem_range.mpr (by have := (send z hz).1; omega),rfl⟩
    intro x hx y hy he
    obtain ⟨_,fx,ax⟩ := send x hx
    obtain ⟨_,fy,ay⟩ := send y hy
    have eq := fx.eq fy he
    have lx := (mem_filter.mp hx).2.1
    have ly := (mem_filter.mp hy).2.1
    unfold shift at *
    split_ifs at ax ay eq <;> omega
  have incl : U ⊆ middle ∪ (range (L-1) ∪ Ico (P+1-L) P) := by
    intro z hz
    have hz' := mem_range.mp (mem_filter.mp hz).1
    simp only [middle,mem_union,mem_filter,hz,true_and,mem_range,mem_Ico]
    omega
  have bnd := (card_le_card incl).trans (card_union_le _ _)
  have bnd' := card_union_le (range (L-1)) (Ico (P+1-L) P)
  rw [card_range,Nat.card_Ico] at bnd'
  change U.card ≤ _
  omega

end EBlocks
