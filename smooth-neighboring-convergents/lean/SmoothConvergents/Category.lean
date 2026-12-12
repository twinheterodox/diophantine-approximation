module

public import SmoothConvergents.Transition
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Set


open scoped Topology

/-- The numerator and successor requirements can include smoothness,
growth rates and membership in a specified set of levels. -/
def Supply (p : ℕ) (A : ℕ → ℕ → ℕ → Prop) :=
  ∀ l h : ℝ, 1 < l → l < h → h < 2 → ∀ N : ℕ,
    ∃ v ≥ N, ∃ P Q : ℕ, A v P Q ∧ p^v < Q ∧ Signed (p^v) (P*Q) 1 ∧
      l*(p:ℝ)^v < P ∧ (P:ℝ) < h*p^v

def Hits (p : ℕ) (A : ℕ → ℕ → ℕ → Prop) (N : ℕ) :=
  {x : ℝ | ∃ v ≥ N, ∃ P Q : ℕ, A v P Q ∧ Transition x P (p^v) Q}

theorem dense_hits (p : ℕ) (hp : p.Prime) (A : ℕ → ℕ → ℕ → Prop)
    (hs : Supply p A) (N : ℕ) : Dense ((Icc 1 2)ᶜ ∪ interior (Hits p A N)) := by
  rw [dense_iff_exists_between]
  intro a b hab
  by_cases h₁ : a < 1
  · obtain ⟨x,hx,hy⟩ := exists_between (lt_min hab h₁)
    exact ⟨x,Or.inl (fun h ↦ (lt_min_iff.mp hy).2.not_ge h.1),hx,(lt_min_iff.mp hy).1⟩
  by_cases h₂ : 2 < b
  · obtain ⟨x,hx,hy⟩ := exists_between (max_lt hab h₂)
    exact ⟨x,Or.inl (fun h ↦ (max_lt_iff.mp hx).2.not_ge h.2),(max_lt_iff.mp hx).1,hy⟩
  obtain ⟨l,hal,hlb⟩ := exists_between hab
  obtain ⟨h,hlh,hhb⟩ := exists_between hlb
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have he := (tendsto_pow_atTop_atTop_of_one_lt hp').inv_tendsto_atTop
  obtain ⟨m,hm⟩ := eventually_atTop.mp (he.eventually
    (gt_mem_nhds (lt_min (sub_pos.mpr hal) (sub_pos.mpr hhb))))
  obtain ⟨v,hv,P,Q,hA,hQ,hS,hP,hP'⟩ :=
    hs l h (by linarith) hlh (by linarith) (max N m)
  have hq := pow_pos hp.pos v
  obtain ⟨x,hx⟩ := patch P (p^v) Q hq hQ hS
  refine ⟨x,Or.inr (mem_interior_iff_mem_nhds.mpr ?_),?_⟩
  · filter_upwards [hx] with y hy
    exact ⟨v,by omega,P,Q,hA,hy.1⟩
  have he' : ((p:ℝ)^v)⁻¹ < min (l-a) (b-h) := hm v (by omega)
  have hl := hx.self_of_nhds.2
  rw [Nat.cast_pow] at hl
  have hq' : 0 < (p:ℝ)^v := by positivity
  have hu : 1/((p:ℝ)^v*Q) ≤ ((p:ℝ)^v)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hq' (le_mul_of_one_le_right hq'.le (by exact_mod_cast (show 1 ≤ Q by omega)))
  have hd := abs_lt.mp (hl.trans_le hu)
  constructor <;> linarith [(lt_min_iff.mp he').1,(lt_min_iff.mp he').2,
    (lt_div_iff₀ hq').mpr hP,(div_lt_iff₀ hq').mpr hP']

theorem realization (p : ℕ) (hp : p.Prime) (A : ℕ → ℕ → ℕ → Prop)
    (hs : Supply p A) :
    ∃ G : Set ℝ, Dense G ∧ IsGδ G ∧ ∀ x ∈ G, Irrational x ∧
      (x ∈ Ioo (1:ℝ) 2 → ∀ N : ℕ, x ∈ Hits p A N) := by
  let V (N : ℕ) := (Icc (1:ℝ) 2)ᶜ ∪ interior (Hits p A N)
  have hv (N : ℕ) : IsOpen (V N) := isClosed_Icc.isOpen_compl.union isOpen_interior
  have hg := IsGδ.iInter_of_isOpen hv
  have hd := dense_iInter_of_isOpen hv (dense_hits p hp A hs)
  refine ⟨_,Dense.inter_of_Gδ IsGδ.setOfPred_irrational hg dense_irrational hd,
    IsGδ.setOfPred_irrational.inter hg,?_⟩
  intro x hx
  refine ⟨hx.1,fun ht N ↦ ?_⟩
  have hm : x ∈ V N := mem_iInter.mp hx.2 N
  exact interior_subset (hm.resolve_left (fun hn ↦ hn ⟨ht.1.le,ht.2.le⟩))

end SmoothConvergents
