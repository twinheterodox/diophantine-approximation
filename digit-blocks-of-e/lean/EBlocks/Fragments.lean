module
public import EBlocks.Cuts
@[expose] public section
noncomputable section
namespace EBlocks.Grid
open Finset
open scoped Classical

theorem compressed {α β γ : Type} [DecidableEq β] [DecidableEq γ] (S : Finset α)
    (f : α → β) (g : α → γ)
    (same : ∀ x ∈ S, ∀ y ∈ S, g x = g y → f x = f y) :
    (S.image f).card ≤ (S.image g).card := by
  classical
  by_cases he : S.Nonempty
  · obtain ⟨a,ha⟩ := he
    let pre := fun i => if h : i ∈ S.image g then (mem_image.mp h).choose else a
    apply card_le_card_of_surjOn (fun i => f (pre i))
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    have hg := mem_image_of_mem g hx
    refine ⟨g x,hg,?_⟩
    dsimp only [pre]
    rw [dite_eq_left hg]
    obtain ⟨h₁,h₂⟩ := (mem_image.mp hg).choose_spec
    exact same _ h₁ _ hx h₂
  · simp [not_nonempty_iff_eq_empty.mp he]

def tag (L x : ℕ) := (x/L,decide (x%L = 0))

variable {P L h x y a J : ℕ} {u : ℕ → ℕ}

theorem tags_le (hL : 0 < L) (hJ : P ≤ J*L) :
    ((cuts P L h u).image (tag L)).card ≤ 2*J := by
  have hs : (cuts P L h u).image (tag L) ⊆ range J ×ˢ (univ : Finset Bool) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hL).mpr
      (lt_of_lt_of_le (mem_range.mp (mem_filter.mp hx).1) hJ)),mem_univ _⟩
  simpa [mul_comm] using card_le_card hs

theorem aligned (hx : x ∈ cuts P L h u) (hy : y ∈ cuts P L h u)
    (he : tag L x = tag L y) (lt : x < y) :
    x%L < y%L ∧ src L u x % h = 0 ∧ h ∣ y-x := by
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  simp only [tag,Prod.mk.injEq,decide_eq_decide] at he
  have tx := Nat.mod_add_div x L
  have ty := Nat.mod_add_div y L
  rw [he.1] at tx
  have hl : x%L < y%L := by omega
  have hu : src L u x % h = 0 := by omega
  have hv : src L u y % h = 0 := by omega
  refine ⟨hl,hu,?_⟩
  have e : src L u x ≡ src L u y [MOD h] := hu.trans hv.symm
  unfold src at e
  rw [he.1] at e
  rw [show y-x = y%L-x%L by omega]
  exact (Nat.modEq_iff_dvd' hl.le).mp (Nat.ModEq.add_left_cancel' _ e)

theorem remainders (hL : 0 < L) (hJ : P ≤ J*L) (ha : a ∣ h) :
    ((cuts P L h u).image (fun x => x%a)).card ≤ 2*J := by
  refine le_trans (compressed _ _ (tag L) ?_) (tags_le hL hJ)
  intro x hx y hy e
  rcases lt_trichotomy x y with lt|eq|gt
  · exact (Nat.modEq_iff_dvd' lt.le).mpr (ha.trans (aligned hx hy e lt).2.2)
  · rw [eq]
  · exact ((Nat.modEq_iff_dvd' gt.le).mpr (ha.trans (aligned hy hx e.symm gt).2.2)).symm

theorem full_before (hL : 0 < L) (hx : x ∈ cuts P L h u) (hy : y ∈ cuts P L h u)
    (he : tag L x = tag L y) (lt : x < y) :
    width P L h u x = h := by
  obtain ⟨lt',hu,d⟩ := aligned hx hy he lt
  have hl := Nat.mod_lt y hL
  have hp := mem_range.mp (mem_filter.mp hy).1
  have hd := Nat.le_of_dvd (by omega : 0 < y-x) d
  have tx := Nat.mod_add_div x L
  have ty := Nat.mod_add_div y L
  rw [show x/L = y/L from congrArg Prod.fst he] at tx
  unfold width
  omega

theorem fragments (hL : 0 < L) (hJ : P ≤ J*L) :
    ((cuts P L h u).filter fun x => width P L h u x ≠ h).card ≤ 2*J := by
  apply le_trans _ (tags_le (u := u) (h := h) hL hJ)
  apply card_le_card_of_injOn (tag L) (fun x hx => mem_image_of_mem _ (mem_filter.mp hx).1)
  intro x hx y hy e
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  rcases lt_trichotomy x y with lt|eq|gt
  · exact (hx' (full_before hL hx hy e lt)).elim
  · exact eq
  · exact (hy' (full_before hL hy hx e.symm gt)).elim

theorem packing {S U : Finset ℕ} (hh : 0 < h)
    (inside : ∀ x ∈ S, ∀ k < h, x+k ∈ U)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x < y → x+h ≤ y) :
    S.card ≤ U.card / h := by
  apply (Nat.le_div_iff_mul_le hh).mpr
  rw [← card_range h,← card_product]
  apply card_le_card_of_injOn (fun t : ℕ × ℕ => t.1 + t.2)
  · rintro ⟨x,k⟩ hx
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    exact inside x h₁ k (mem_range.mp h₂)
  rintro ⟨x,k⟩ hx ⟨y,l⟩ hy e
  simp only [mem_coe,mem_product,mem_range] at hx hy
  change x+k = y+l at e
  rcases lt_trichotomy x y with lt|eq|gt
  · have := sep x hx.1 y hy.1 lt
    omega
  · simp only [Prod.mk.injEq]
    omega
  · have := sep y hy.1 x hx.1 gt
    omega

end EBlocks.Grid
