module
public import CurveDigits.Uniform
@[expose] public section
noncomputable section
namespace CurveDigits.Frame
open Finset IntermediateField
open scoped Classical
variable (w : Frame) {ι : Type} [Fintype ι]

/-- Arithmetic proposition, including passage to the limit. -/
theorem eliminate {F : Periods} (st : w.Subspace F) (β : ι → ℂ) (mem : ∀ i, β i ∈ F)
    (ind : LinearIndependent ℚ β) (x : ι → ℂ) (hx : ∀ i, w.Good (w.c (x i)))
    (rel : ∑ i, β i * x i = 0) (i : ι) : x i = 0 := by
  obtain ⟨Z,hfree,hz,r,hr,ha⟩ := w.normalize hx
  obtain ⟨K,hK⟩ := w.uniform st β mem ind Z hfree hz
  let S := Set.univ.pi fun _ : ι => (w.space Z : Set w.Ω)
  let A := {v : ι → w.Ω | ‖v i‖ ≤ K * ‖∑ k, w.c (β k) * v k‖}
  have cl : IsClosed A := isClosed_le (by fun_prop) (by fun_prop)
  have sub : S ⊆ A := fun v hv => hK v (fun j => hv j (Set.mem_univ _)) i
  have hm : (fun k => r * w.c (x k)) ∈ closure S := by
    unfold S
    rw [closure_pi_set]
    exact fun k _ => ha k
  have h : ‖r * w.c (x i)‖ ≤ K * ‖∑ k, w.c (β k) * (r * w.c (x k))‖ :=
    closure_minimal sub cl hm
  have e : ∑ k, w.c (β k) * (r * w.c (x k)) = 0 := by
    calc
      _ = r * w.c (∑ k, β k * x k) := by
        rw [map_sum, mul_sum]
        exact sum_congr rfl (fun _ _ => by rw [map_mul,mul_left_comm])
      _ = 0 := by rw [rel,map_zero,mul_zero]
  rw [e,norm_zero,mul_zero,norm_le_zero_iff,mul_eq_zero,map_eq_zero] at h
  exact h.resolve_left hr

def generated : Subalgebra ℚ ℂ where
  carrier := {x | w.Good (w.c x)}
  add_mem' := by
    intro x y hx hy
    change w.Good (w.c (x+y))
    rw [map_add]
    exact Good.add w hx hy
  mul_mem' := by
    intro x y hx hy
    change w.Good (w.c (x*y))
    rw [map_mul]
    exact Good.mul w hx hy
  zero_mem' := by
    change w.Good (w.c 0)
    rw [map_zero]
    exact Good.weight w w.L.zero_mem
  one_mem' := by
    change w.Good (w.c 1)
    rw [map_one]
    exact Good.weight w w.L.one_mem
  algebraMap_mem' := by
    intro q
    change w.Good (w.c (q : ℂ))
    rw [map_ratCast]
    exact Good.weight w (by simp)

theorem common {S : Set ℂ} (x : ι → ℂ) (hx : ∀ i, x i ∈ adjoin ℚ S) :
    ∃ b ∈ Algebra.adjoin ℚ S, b ≠ (0 : ℂ) ∧ ∀ i, b * x i ∈ Algebra.adjoin ℚ S := by
  let A := Algebra.adjoin ℚ S
  have each (i : ι) : ∃ b ∈ A, b ≠ (0 : ℂ) ∧ b * x i ∈ A := by
    obtain ⟨r,hr,s,hs,e⟩ := mem_adjoin_iff_div.mp (hx i)
    by_cases h : s = 0
    · exact ⟨1,A.one_mem,one_ne_zero,by rw [e,h,div_zero,mul_zero]; exact A.zero_mem⟩
    exact ⟨s,hs,h,by rw [e,mul_div_cancel₀ _ h]; exact hr⟩
  choose b hb hn hp using each
  refine ⟨∏ i, b i,A.prod_mem (fun i _ => hb i), prod_ne_zero_iff.mpr
    (fun i _ => hn i),fun i => ?_⟩
  rw [← prod_erase_mul _ b (mem_univ i),mul_assoc]
  exact A.mul_mem (A.prod_mem (fun j _ => hb j)) (hp i)

/-- Use only finitely many generators for each putative relation. -/
theorem disjoint (F : Periods) (S : Set ℂ)
    (localize : ∀ T : Finset ℂ, ↑T ⊆ S →
      ∃ v : Frame, v.Subspace F ∧ ∀ t ∈ T, v.Good (v.c t)) :
    F.LinearDisjoint (adjoin ℚ S) := by
  let b := Module.Free.chooseBasis ℚ F
  apply LinearDisjoint.of_basis_left b
  rw [linearIndependent_iff_finset_linearIndependent]
  intro I
  let β : I → ℂ := fun i => (b i.val).val
  have ind : LinearIndependent ℚ β :=
    (b.linearIndependent.map' F.val.toLinearMap (LinearMap.ker_eq_bot.mpr F.val.injective)).comp
      _ Subtype.val_injective
  rw [Fintype.linearIndependent_iff]
  intro a he i
  let x (k : I) := (a k).val
  choose U hU hx using fun k => exists_finset_of_mem_adjoin (a k).property
  let T := univ.biUnion U
  have ht : ↑T ⊆ S := by
    intro t ht
    obtain ⟨k,_,h⟩ := mem_biUnion.mp ht
    exact hU k h
  obtain ⟨v,st,hv⟩ := localize T ht
  have xm (k : I) : x k ∈ adjoin ℚ (↑T : Set ℂ) :=
    adjoin.mono ℚ _ _ (show (↑(U k) : Set ℂ) ⊆ ↑T from subset_biUnion_of_mem U (mem_univ k)) (hx k)
  obtain ⟨r,_,hr,h⟩ := common x xm
  have inc : Algebra.adjoin ℚ (↑T : Set ℂ) ≤ v.generated := Algebra.adjoin_le (fun t ht => hv t ht)
  have rel : ∑ k, β k * (r*x k) = 0 := by
    have he' : ∑ k, x k * β k = 0 := he
    rw [← mul_zero r, ← he', mul_sum]
    exact sum_congr rfl (fun k _ => by ring)
  have e := v.eliminate st β (fun k => (b k.val).property) ind _ (fun k => inc (h k)) rel i
  exact Subtype.ext ((mul_eq_zero.mp e).resolve_left hr)
end CurveDigits.Frame
