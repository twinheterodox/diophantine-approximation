module
public import EBlocks.Residual
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι]

def restricted (v : ι → ℝ) (T H : ℝ) (S : Set ι) : Submodule ℚ (ι → ℚ) :=
  span ℚ ((fun c : ι → ℤ => fun i => (c i : ℚ)) ''
    {c | SmallVector v T H c ∧ ∀ i ∈ S, c i = 0})

theorem restricted_zero {v : ι → ℝ} {T H : ℝ} {S : Set ι} {x : ι → ℚ}
    (hx : x ∈ restricted v T H S) (i : ι) (hi : i ∈ S) : x i = 0 := by
  unfold restricted at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨c,hc,rfl⟩ := h
    simp [hc.2 i hi]
  | zero => rfl
  | add _ _ _ _ h k => simp [h,k]
  | smul _ _ _ h => simp [h]

/-- Cramer's rule on the excluded coordinates gives generators of
controlled size for the intersection with any coordinate subspace. -/
theorem restricted_span {N : ℕ} {H T : ℝ} (hn : 100 ≤ N) (hh : 1 ≤ H)
    (hn' : Fintype.card ι ≤ N) (v : ι → ℝ) (S : Set ι) {x : ι → ℚ}
    (hx : x ∈ relations v T H) (hz : ∀ i ∈ S, x i = 0) :
    x ∈ restricted v T (3*(N:ℝ)^2*H) S := by
  let G := {c : ι → ℤ | SmallVector v T H c}
  let a : G → S → ℚ := fun c i => (c.val i:ℚ)
  obtain ⟨s,hi,hs⟩ := basis_indices a
  let : Finite s := hi.finite_of_isNoetherian
  let : Fintype s := Fintype.ofFinite s
  have hsN : Fintype.card S ≤ N := (Fintype.card_subtype_le _).trans hn'
  have hk := hi.fintype_card_le_finrank
  rw [finrank_pi] at hk
  let A : s → ι → ℤ := fun j => j.val.val
  let L := span ℚ (Set.range fun j : s => fun i => (A j i : ℚ))
  let R := restricted v T (3*(N:ℝ)^2*H) S
  have hle : relations v T H ≤ L ⊔ R := by
    apply span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    have hmem : (fun i : S => (b i:ℚ)) ∈ span ℚ (Set.range fun j : s => a j) := by
      rw [hs]
      exact subset_span ⟨⟨b,hb⟩,rfl⟩
    obtain ⟨d,c,hd,hd',hc,he⟩ := bounded_representation hn hh hsN
      (fun j i => A j i) (fun i => b i) (fun j i => j.val.property.1 i) (fun i => hb.1 i) hi hmem
    let r : ι → ℤ := fun i => d*b i - ∑ j, c j * A j i
    have hr : SmallVector v T (3*(N:ℝ)^2*H) r :=
      residual_small hn hh (hk.trans hsN) v A b (fun j => j.val.property) hb c d hd' hc
    have hrz (i : ι) (hi : i ∈ S) : r i = 0 := sub_eq_zero.mpr (he ⟨i,hi⟩).symm
    let y := ∑ j, (c j:ℚ) • (fun i => (A j i:ℚ))
    have hy : y ∈ L := L.sum_mem fun j _ => L.smul_mem _ (subset_span ⟨j,rfl⟩)
    apply ((L ⊔ R).smul_mem_iff (show (d:ℚ) ≠ 0 by exact_mod_cast hd)).mp
    refine mem_sup.mpr ⟨y,hy,fun i => (r i:ℚ),subset_span ⟨r,⟨hr,hrz⟩,rfl⟩,?_⟩
    ext i
    simp [r,y,Finset.sum_apply]
  obtain ⟨y,hy,z,hz',he⟩ := mem_sup.mp (hle hx)
  have hy0 : y = 0 := by
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℚ).mp hy
    have hsum : ∑ j : s, c j • a j = 0 := by
      ext i
      have hyi : y i = 0 := by
        have h := congrFun he i
        rw [Pi.add_apply,restricted_zero hz' i i.property,add_zero,hz i i.property] at h
        exact h
      simpa [a,A,Finset.sum_apply,hyi] using congrFun hc i.val
    have hcz := Fintype.linearIndependent_iff.mp hi c hsum
    rw [← hc]
    simp [hcz]
  rw [hy0,zero_add] at he
  exact he ▸ hz'

end EBlocks
