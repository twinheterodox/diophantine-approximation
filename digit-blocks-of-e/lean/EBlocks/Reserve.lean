module
public import EBlocks.FactorRank
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module
open scoped Classical
variable {α L U V : Type} [Fintype α] [Fintype L] {j : ℕ}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem graded_steps (e : U ≃ Powers α j × L) (v : U → V)
    (S : Finset U) (stable : ∀ x ∈ S, ∀ f, changePower e f x ∈ S)
    (mul : α → Module.End ℚ V)
    (hm : ∀ i, ∀ x ∈ S, mass (e x).1 < j → mul i (v x) = v (changePower e (raisePower i) x)) :
    ∀ m < j, (m+1) * finrank ℚ (space v (S.filter (fun x => mass (e x).1 ≤ m+1))) ≤
      (m+1 + Fintype.card α) * finrank ℚ (space v (S.filter (fun x => mass (e x).1 ≤ m))) := by
  intro m h
  let T := S.filter (fun x => mass (e x).1 ≤ m+1)
  have he : S.filter (fun x => mass (e x).1 ≤ m) = T.filter (fun x => mass (e x).1 < m+1) := by
    ext x
    simp only [T,mem_filter]
    grind
  rw [he]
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
  apply lower_cap v T a (m+1) p mul (fun x hx => (mem_filter.mp hx).2)
  · intro i x hx h
    obtain ⟨hl,he,hg⟩ := low i x h
    have hpx : mass (e (p i x)).1 < m+1 := by
      have ee : mass (e x).1 = mass (e (p i x)).1 + 1 := by
        conv => lhs; rw [← hg]
        simp only [g,changePower,Equiv.apply_symm_apply]
        exact (raised i _ hl).2
      have := (mem_filter.mp hx).2
      omega
    have ht : p i x ∈ S := stable x (mem_filter.mp hx).1 _
    have ht' : p i x ∈ T := mem_filter.mpr ⟨ht,by omega⟩
    refine ⟨ht',hpx,he,(hm i _ ht hl).trans (congrArg v hg),?_⟩
    intro z hz
    obtain ⟨hs,hle⟩ := mem_filter.mp hz
    obtain ⟨hw,hg'⟩ := earlier_up i _ _ hle hl
    have hw' : mass (e (g i z)).1 ≤ m+1 := by
      have hu : mass (e z).1 ≤ mass (e (p i x)).1 := (Prod.Lex.toLex_lt_toLex'.mp hle).1
      simp only [g,changePower,Equiv.apply_symm_apply]
      rw [(raised i _ hw).2]
      omega
    have hz' := (mem_filter.mp hs).1
    exact ⟨g i z,mem_filter.mpr ⟨mem_filter.mpr ⟨stable z hz' _,hw'⟩,hg ▸ hg'⟩,hm i z hz' hw⟩
  · intro i x _ hx y _ hy h
    exact (low i x hx).2.2.symm.trans ((congrArg (g i) h).trans (low i y hy).2.2)

theorem graded_reserve (e : U ≃ Powers α j × L) (v : U → V)
    (S : Finset U) (stable : ∀ x ∈ S, ∀ f, changePower e f x ∈ S)
    (mul : α → Module.End ℚ V)
    (hm : ∀ i, ∀ x ∈ S, mass (e x).1 < j → mul i (v x) = v (changePower e (raisePower i) x))
    (d s : ℕ) (hd : 1 ≤ Fintype.card α) (hs : s ≤ j) (he : j = d*s*Fintype.card α) :
    (d-1)*finrank ℚ (space v S) ≤ d*finrank ℚ (space v (S.filter (fun x => mass (e x).1 ≤ j-s))) := by
  let r := fun m => finrank ℚ (space v (S.filter (fun x => mass (e x).1 ≤ m)))
  have h := reserve r hd hs (graded_steps e v S stable mul hm)
  have hj : r j = finrank ℚ (space v S) := by
    unfold r
    rw [filter_true_of_mem (fun x _ => show mass (e x).1 ≤ j from (e x).1.property)]
  rw [hj] at h
  change _ ≤ d*r (j-s)
  by_cases h0 : d = 0
  · simp [h0]
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos j)
  have hh : d-1+1 = d := by omega
  have hh' := congrArg (fun a => (j+1)*a*finrank ℚ (space v S)) hh
  have hj' := congrArg (fun a => a*finrank ℚ (space v S)) he
  linarith [Nat.mul_le_mul_left d h]

end EBlocks
