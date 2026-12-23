module
public import EBlocks.Reserve
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module
open scoped Classical
variable {α γ : Type} [Fintype α] [Fintype γ] {W j k : ℕ}

def capped (α γ : Type) [Fintype α] [Fintype γ] (W j k l c : ℕ) :
    Finset (Labels α γ W j k) :=
  ((rowsAt α γ W j k l).filter fun u => mass u.2.1 ≤ j-c).filter fun u => mass u.2.2 ≤ k-c

theorem many_caps {c : ℕ} (hc : 0 < c) {N : ℕ} {H T t : ℝ} {y : α → ℝ} {x : γ → ℝ}
    (hy : ∀ i, |y i| ≤ 1) (hx : ∀ l, |x l| ≤ 1)
    (hn : 100 ≤ N) (hh : 1 ≤ H) (hn' : dimension W (Fintype.card α) (Fintype.card γ) j k ≤ N)
    (hd : 0 < Fintype.card α) (hr : 0 < Fintype.card γ)
    (hj : j = 4*c*Fintype.card α) (hk : k = 1000*c*Fintype.card γ)
    (hp : relations (monoValue (W := W) (j := j) (k := k) t y x) T H =
      relations (monoValue t y x) T ((N:ℝ)^64*H)) (s : ℕ) :
    let a := coordinate (monoValue (W := W) (j := j) (k := k) t y x) T H
    749 * finrank ℚ (level a s) ≤ 1000 * finrank ℚ (space a (capped α γ W j k s c)) := by
  let v := monoValue (W := W) (j := j) (k := k) t y x
  let a := coordinate v T H
  let S := rowsAt α γ W j k s
  let S' := S.filter fun u => mass u.2.1 ≤ j-c
  have actionY (i : α) := product_action hn hh hn' hp (fun u => mass u.2.1 < j)
    (changePower yOrder (raisePower i)) (hy i) (by
      intro u hu
      change monoValue t y x (u.1,raisePower i u.2.1,u.2.2) = _
      simp only [monoValue,eval_raise i u.2.1 hu]
      ring)
  have actionX (l : γ) := product_action hn hh hn' hp (fun u => mass u.2.2 < k)
    (changePower xOrder (raisePower l)) (hx l) (by
      intro u hu
      change monoValue t y x (u.1,u.2.1,raisePower l u.2.2) = _
      simp only [monoValue,eval_raise l u.2.2 hu]
      ring)
  choose f hf using actionY
  choose g hg using actionX
  have h₁ : (4-1)*finrank ℚ (space a S) ≤ 4*finrank ℚ (space a S') :=
    graded_reserve yOrder a S (fun u hu _ => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩)
      f (fun i u _ => hf i u) 4 c hd (by rw [hj]; nlinarith) hj
  have h₂ : (1000-1)*finrank ℚ (space a S') ≤ 1000*finrank ℚ (space a (capped α γ W j k s c)) := by
    refine graded_reserve xOrder a S' ?_ g (fun l u _ => hg l u) 1000 c hr (by rw [hk]; nlinarith) hk
    intro u hu _
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h₁).2⟩,h₂⟩
  have hs : space a S = level a s := by simp [space,level,S,rowsAt]
  rw [hs] at h₁
  dsimp only
  change 749 * finrank ℚ (level a s) ≤ 1000 * finrank ℚ (space a (capped α γ W j k s c))
  omega

end EBlocks
