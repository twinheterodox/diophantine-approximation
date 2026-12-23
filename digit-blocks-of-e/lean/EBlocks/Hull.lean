module
public import EBlocks.ShortVector
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {M m : ℕ} {B T : ℝ}
  {G : Matrix ι ι ℤ} {a : ι → ℕ} {β : ι → ℝ} {S : Submodule ℚ (ι → ℚ)}

def splitHull (a : ι → ℕ) (V : Submodule ℚ (Fin M × ι → ℚ)) : Submodule ℚ (ι → ℚ) :=
  span ℚ {w | ∃ x ∈ V, ∃ (q : Fin M) (k : ℕ), w = blockMap a k (fun i => x (q,i))}

omit [Fintype ι] in
theorem split_hull (a : ι → ℕ) (V : Submodule ℚ (Fin M × ι → ℚ)) :
    splitSpace (blockMap a) (splitHull a V) := by
  intro j
  rw [splitHull,Submodule.map_span]
  apply span_le.mpr
  rintro _ ⟨_,⟨x,hx,q,k,rfl⟩,rfl⟩
  by_cases he : j = k
  · have hid : ∀ w, blockMap a j (blockMap a k w) = blockMap a k w := by
      intro w; ext i; by_cases h : a i = k <;> simp [blockMap,he,h]
    rw [hid]
    exact subset_span ⟨x,hx,q,k,rfl⟩
  · have hz : ∀ w, blockMap a j (blockMap a k w) = 0 := by
      intro w; ext i
      by_cases hi : a i = j <;> simp [blockMap,hi,he]
    rw [hz]
    exact zero_mem _

theorem hull_contains {V : Submodule ℚ (Fin M × ι → ℚ)} {x : Fin M × ι → ℚ} (hx : x ∈ V)
    (a : ι → ℕ) (q : Fin M) : (fun i => x (q,i)) ∈ splitHull a V := by
  have he : (fun i => x (q,i)) =
      ∑ k ∈ univ.image a, blockMap a k (fun i => x (q,i)) := by
    ext i; simp [blockMap,Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ fun k _ => subset_span ⟨x,hx,q,k,rfl⟩

theorem short_column (h : PadeData G a β B T) (hs : Best G a β S) :
    ∃ c : ι → ℤ, c ≠ 0 ∧ (fun i => (c i:ℚ)) ∈
      splitHull a (smallKernel G a β (64*Fintype.card ι^2) B) ∧
      ∀ i, |(c i:ℝ)| ≤ exp ((Fintype.card ι:ℝ)^20*B) := by
  have hu := h.1
  have hp : 0 < Fintype.card ι := by omega
  obtain ⟨c,hc,hm,hb⟩ := short_exists (small_nonempty h hs (m := 64*Fintype.card ι^2) (by positivity))
  obtain ⟨⟨q,i⟩,hi⟩ := Function.ne_iff.mp hc
  exact ⟨fun l => c (q,l),fun he => hi (congrFun he i),hull_contains hm a q,
    fun j => (hb (q,j)).trans (exp_le_exp.mpr (initial_cost hu h.2.1))⟩

theorem hull_recovery (h : PadeData G a β B T) (hs : Best G a β S)
    (hm : 64 * Fintype.card ι ^ 2 ≤ m)
    (hu : (finrank ℚ (smallKernel G a β m B):ℤ) ≤
      (m:ℤ)*gain G β (splitHull a (smallKernel G a β m B)) + 2*(Fintype.card ι:ℤ)^2) :
    splitHull a (smallKernel G a β m B) = S ∧
    8*((Fintype.card ι:ℤ) + (m:ℤ)*gain G β (splitHull a (smallKernel G a β m B)) -
      finrank ℚ (smallKernel G a β m B) + 2*(Fintype.card ι:ℤ)^2) ≤ m :=
  gain_gap h hs (split_hull _ _) hm (many_solutions h hs m) hu

end EBlocks
