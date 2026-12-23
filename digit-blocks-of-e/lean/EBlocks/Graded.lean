module
public import EBlocks.Exponents
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module
open scoped Classical
variable {α L U V : Type} [Fintype α] [Fintype L] {j : ℕ}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

def changePower (e : U ≃ Powers α j × L) (f : Powers α j → Powers α j) (x : U) :=
  e.symm (f (e x).1,(e x).2)

theorem graded_bound (e : U ≃ Powers α j × L) (v : U → V)
    (S : Finset U) (stable : ∀ x ∈ S, ∀ f, changePower e f x ∈ S)
    (mul : α → Module.End ℚ V)
    (hm : ∀ i, ∀ x ∈ S, mass (e x).1 < j → mul i (v x) = v (changePower e (raisePower i) x)) :
    j * finrank ℚ (space v S) ≤ (j + Fintype.card α) *
      finrank ℚ (space v (S.filter (fun x => mass (e x).1 < j))) := by
  let : LinearOrder α := LinearOrder.lift' _ (Fintype.equivFin α).injective
  let r := Fintype.equivFin L
  let key := fun x => toLex (mass (e x).1,toLex (toLex (e x).1.val,r (e x).2))
  have hi : Function.Injective key := by
    intro x y h
    simp only [key,toLex_inj,Prod.mk.injEq,r.apply_eq_iff_eq] at h
    exact e.injective (Prod.ext (Subtype.ext h.2.1) h.2.2)
  let : LinearOrder U := LinearOrder.lift' key hi
  let a : α → U → ℕ := fun i x => (e x).1.val i
  let p := fun i => changePower e (lowerPower i)
  let g := fun i => changePower e (raisePower i)
  have low (i : α) (x : U) (hx : 0 < a i x) :
      mass (e (p i x)).1 < j ∧ a i x = a i (p i x)+1 ∧ g i (p i x) = x := by
    obtain ⟨hc,he,hg⟩ := lowered i (e x).1 hx
    simp [p,changePower,a,g,hc,he,hg]
  have earlier_up (i : α) (x z : U) (hz : z < x) (hx : mass (e x).1 < j) :
      mass (e z).1 < j ∧ g i z < g i x := by
    change key z < key x at hz
    have hm : mass (e z).1 ≤ mass (e x).1 := (Prod.Lex.toLex_lt_toLex'.mp hz).1
    have hl := hm.trans_lt hx
    refine ⟨hl,?_⟩
    change key (g i z) < key (g i x)
    simp only [key,g,changePower,Equiv.apply_symm_apply,(raised i _ hl).1,(raised i _ hx).1,
      (raised i _ hl).2,(raised i _ hx).2,Prod.Lex.lt_iff,ofLex_toLex] at hz ⊢
    rcases hz with h | ⟨h,h' | ⟨h',h''⟩⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega,Or.inl (add_lt_add_left h' (toLex (unitExp i)))⟩
    · rw [toLex_inj] at h'
      exact Or.inr ⟨by omega,Or.inr ⟨by rw [h'],h''⟩⟩
  apply lower_cap v S a j p mul (fun x _ => (e x).1.property)
  · intro i x hx h
    obtain ⟨hl,he,hg⟩ := low i x h
    have ht : p i x ∈ S := stable x hx _
    refine ⟨ht,hl,he,(hm i _ ht hl).trans (congrArg v hg),?_⟩
    intro z hz
    obtain ⟨hs,hle⟩ := mem_filter.mp hz
    obtain ⟨hw,hg'⟩ := earlier_up i _ _ hle hl
    exact ⟨g i z,mem_filter.mpr ⟨stable z hs _,hg ▸ hg'⟩,hm i z hs hw⟩
  · intro i x _ hx y _ hy h
    exact (low i x hx).2.2.symm.trans ((congrArg (g i) h).trans (low i y hy).2.2)

end EBlocks
