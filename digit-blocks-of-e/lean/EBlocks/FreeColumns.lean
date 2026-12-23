module
public import EBlocks.PolyCramer
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι κ : Type} [Fintype κ]

theorem kernel_free (L : (κ → ℝ) →ₗ[ℝ] (ι → ℝ))
    (s : Set κ) (S : Submodule ℝ (κ → ℝ)) (hs : S ≤ LinearMap.ker L)
    (hi : LinearIndependent ℝ (fun i : s => L (Pi.single (i:κ) 1)))
    (hf : ∀ j ∉ s, Pi.single j (1:ℝ) ∈ S ⊔
      span ℝ (Set.range (fun i : s => (Pi.single (i:κ) 1 : κ → ℝ)))) :
    S = LinearMap.ker L := by
  let V := span ℝ (Set.range (fun i : s => (Pi.single (i:κ) 1 : κ → ℝ)))
  have h (j : κ) : Pi.single j (1:ℝ) ∈ S ⊔ V := by
    by_cases hj : j ∈ s
    · exact (le_sup_right : V ≤ S ⊔ V) (subset_span ⟨⟨j,hj⟩,rfl⟩)
    · exact hf j hj
  apply le_antisymm hs
  intro x hx
  have hsum : ∑ i, x i • Pi.single i (1:ℝ) = x := by
    ext j; simp [Finset.sum_apply,Pi.single_apply]
  have hx' : x ∈ S ⊔ V := by
    rw [← hsum]
    exact (S ⊔ V).sum_mem
      (fun i _ => (S ⊔ V).smul_mem (x i) (h i))
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp hx'
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun ℝ).mp hz
  have hy' := LinearMap.mem_ker.mp (hs hy)
  rw [LinearMap.mem_ker,map_add,hy',zero_add,map_sum] at hx
  simp_rw [map_smul] at hx
  have hc : c = 0 := funext (Fintype.linearIndependent_iff.mp hi c hx)
  simpa [hc] using hy

theorem relation_coeff {N : ℕ} {H : ℝ} (s : Set κ) {j : κ} (hj : j ∉ s)
    {d : ℤ[X]} {c : s → ℤ[X]} (hd : CoeffBound d N (exp H))
    (hc : ∀ i, CoeffBound (c i) N (exp H)) (i : κ) :
    CoeffBound ((Pi.single j d : κ → ℤ[X]) i - ∑ k : s, (Pi.single (k:κ) (c k) : κ → ℤ[X]) i) N (exp H) := by
  by_cases hi : i ∈ s
  · have he : (∑ k : s, (Pi.single (k:κ) (c k) : κ → ℤ[X]) i) = c ⟨i,hi⟩ := by
      rw [sum_eq_single (⟨i,hi⟩ : s)]
      · exact Pi.single_eq_same _ _
      · intro k _ hk
        exact Pi.single_eq_of_ne (show i ≠ (k:κ) from fun h => hk (Subtype.ext h.symm)) _
      · simp
    rw [he,Pi.single_eq_of_ne (show i ≠ j from fun e => hj (e ▸ hi)),zero_sub]
    simpa [CoeffBound] using hc ⟨i,hi⟩
  · have he (k : s) : (Pi.single (k:κ) (c k) : κ → ℤ[X]) i = 0 :=
      Pi.single_eq_of_ne (show i ≠ (k:κ) from fun e => hi (e.symm ▸ k.property)) _
    simp_rw [he,sum_const_zero,sub_zero]
    by_cases hij : i = j
    · simpa [hij] using hd
    · simp [hij,CoeffBound,(exp_pos H).le]

end EBlocks
