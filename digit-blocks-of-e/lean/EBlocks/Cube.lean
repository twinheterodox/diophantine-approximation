module
public import EBlocks.Project
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ] {K : ℕ} {H : ℝ}

def cube (x : ι → Fin K) (i : ι) : ℚ := (x i).val

theorem count_cube (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) {Z : ℤ} (hz : 0 ≤ Z)
    (hk : (K:ℝ) - 1 ≤ exp H)
    (ho : ∀ (x : ι → Fin K) j, ∃ y : ℤ, -Z ≤ y ∧ y ≤ Z ∧ (y:ℚ) = f (cube x) j) :
    K ^ Fintype.card ι ≤
      (2 * Z.toNat + 1)^finrank ℚ f.range * K^finrank ℚ (shortSpace f H) := by
  obtain ⟨r,hr⟩ := detection f.range
  obtain ⟨s,hs⟩ := detection (shortSpace f H)
  choose y hy using ho
  let h (x : ι → Fin K) : (Fin (finrank ℚ f.range) → Set.Icc (-Z) Z) ×
      (Fin (finrank ℚ (shortSpace f H)) → Fin K) :=
    (fun i => ⟨y x (r i),(hy _ _).1,(hy _ _).2.1⟩,x ∘ s)
  have inj : Function.Injective h := by
    intro x x' he
    have hout : f (cube x) - f (cube x') = 0 := by
      apply hr _ (f.range.sub_mem (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _))
      intro i
      have hi : y x (r i) = y x' (r i) :=
        congrArg Subtype.val (congrFun (congrArg Prod.fst he) i)
      rw [Pi.sub_apply,← (hy _ _).2.2,← (hy _ _).2.2,hi,sub_self]
    have hm : cube x - cube x' ∈ shortSpace f H := by
      apply subset_span
      let c := fun i => ((x i).val:ℤ) - (x' i).val
      have hd : cube x - cube x' = fun i => (c i:ℚ) := by ext; simp [cube,c]
      refine ⟨c,?_,?_,hd⟩
      · intro i
        apply le_trans _ hk
        have hl : |c i| ≤ (K:ℤ)-1 := by unfold c; rw [abs_le]; omega
        exact_mod_cast hl
      · rw [← hd,map_sub,hout]
    have hx : cube x - cube x' = 0 := by
      apply hs _ hm
      intro i
      have hi : x (s i) = x' (s i) := congrFun (congrArg Prod.snd he) i
      simp [cube,hi]
    ext i
    have he' := congrFun (sub_eq_zero.mp hx) i
    simpa [cube] using he'
  have hc := Fintype.card_le_of_injective _ inj
  have hn : Fintype.card (Set.Icc (-Z) Z) = 2*Z.toNat+1 := by
    rw [Fintype.card_Icc,Int.card_Icc]
    omega
  simpa [Fintype.card_fun,hn] using hc

end EBlocks
