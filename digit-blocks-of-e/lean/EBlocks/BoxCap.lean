module
public import EBlocks.Graded
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module
open scoped Classical
variable {α γ : Type} [Fintype α] [Fintype γ] {W j k : ℕ}

def yOrder : Labels α γ W j k ≃ Powers α j × Fin W × Powers γ k where
  toFun u := (u.2.1,u.1,u.2.2)
  invFun u := (u.2.1,u.1,u.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def xOrder : Labels α γ W j k ≃ Powers γ k × Fin W × Powers α j where
  toFun u := (u.2.2,u.1,u.2.1)
  invFun u := (u.2.1,u.2.2,u.1)
  left_inv _ := rfl
  right_inv _ := rfl

def rowsAt (α γ : Type) [Fintype α] [Fintype γ] (W j k s : ℕ) : Finset (Labels α γ W j k) :=
  univ.filter fun u => u.1.val < s

def reduced (α γ : Type) [Fintype α] [Fintype γ] (W j k s : ℕ) : Finset (Labels α γ W j k) :=
  ((rowsAt α γ W j k s).filter fun u => mass u.2.1 < j).filter fun u => mass u.2.2 < k

theorem product_action {N : ℕ} {H T z : ℝ} {v : Labels α γ W j k → ℝ}
    (hn : 100 ≤ N) (hh : 1 ≤ H) (hn' : dimension W (Fintype.card α) (Fintype.card γ) j k ≤ N)
    (hp : relations v T H = relations v T ((N:ℝ)^64*H))
    (p : Labels α γ W j k → Prop) (g : Labels α γ W j k → Labels α γ W j k)
    (hz : |z| ≤ 1) (he : ∀ u, p u → v (g u) = z*v u) :
    ∃ f : Module.End ℚ ((_ → ℚ) ⧸ relations v T H), ∀ u, p u →
      f (coordinate v T H u) = coordinate v T H (g u) := by
  have ha : acts (letter g p) v z T {u | ¬p u} :=
    letter_acts g p hz (fun u _ => he u) (fun _ h hn => (h hn).elim)
  obtain ⟨f,hf⟩ := letter_action hn hh ((labels_card α γ W j k).le.trans hn') hp _ _ ha
  exact ⟨f, fun u hu => (hf u (fun h => h hu)).trans (ite_eq_left hu)⟩

theorem box_cap {N : ℕ} {H T t : ℝ} {y : α → ℝ} {x : γ → ℝ}
    (hy : ∀ i, |y i| ≤ 1) (hx : ∀ l, |x l| ≤ 1)
    (hn : 100 ≤ N) (hh : 1 ≤ H) (hn' : dimension W (Fintype.card α) (Fintype.card γ) j k ≤ N)
    (hd : 0 < Fintype.card α) (hr : 0 < Fintype.card γ)
    (hj : j = 3*Fintype.card α) (hk : k = 1000*Fintype.card γ)
    (hp : relations (monoValue (W := W) (j := j) (k := k) t y x) T H =
      relations (monoValue t y x) T ((N:ℝ)^64*H)) (s : ℕ) :
    let a := coordinate (monoValue (W := W) (j := j) (k := k) t y x) T H
    749 * finrank ℚ (level a s) ≤ 1000 * finrank ℚ (space a (reduced α γ W j k s)) := by
  let v := monoValue (W := W) (j := j) (k := k) t y x
  let a := coordinate v T H
  let S := rowsAt α γ W j k s
  let S' := S.filter fun u => mass u.2.1 < j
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
  have h₁ : j * finrank ℚ (space a S) ≤ (j + Fintype.card α) * finrank ℚ (space a S') :=
    graded_bound yOrder a S (fun u hu _ => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩)
      f (fun i u _ => hf i u)
  have h₂ : k * finrank ℚ (space a S') ≤ (k + Fintype.card γ) *
      finrank ℚ (space a (reduced α γ W j k s)) := by
    refine graded_bound xOrder a S' ?_ g (fun l u _ => hg l u)
    intro u hu _
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h₁).2⟩,h₂⟩
  have hs : space a S = level a s := by simp [space,level,S,rowsAt]
  rw [hs] at h₁
  have h₁' := h₁
  have h₂' := h₂
  conv at h₁' => lhs; lhs; rw [hj]
  conv at h₁' => rhs; lhs; lhs; rw [hj]
  conv at h₂' => lhs; lhs; rw [hk]
  conv at h₂' => rhs; lhs; lhs; rw [hk]
  exact two_caps hd hr h₁' h₂'

end EBlocks
