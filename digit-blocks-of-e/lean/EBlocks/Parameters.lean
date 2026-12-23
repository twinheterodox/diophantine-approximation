module
public import EBlocks.Evaluate
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Real
open scoped Classical

def ceilQuot (n g : ℕ) := (n-1)/g+1
def mesh (s : ℕ) := 6291456*s
def stepSize (n s : ℕ) := ceilQuot n (mesh s)
def cellSize (n s : ℕ) := 6291456 * stepSize n s
def types {α : Type} (v : ℕ → α) (S : Finset ℕ) (w : ℕ → ℕ) := (S.image (label v w)).card
def rests (S : Finset ℕ) (a : ℕ) := (S.image (fun x => x%a)).card

variable {n K g s r : ℕ} {v : Word}

theorem ceil_bounds (hn : 1 ≤ n) (hg : 1 ≤ g) :
    1 ≤ ceilQuot n g ∧ g*(ceilQuot n g - 1) < n ∧ n ≤ g * ceilQuot n g := by
  have := Nat.mod_add_div (n-1) g
  have := Nat.mod_lt (n-1) hg
  unfold ceilQuot
  rw [Nat.mul_add,Nat.mul_one]
  simp only [Nat.add_sub_cancel]
  refine ⟨Nat.succ_pos _,?_,?_⟩ <;> omega

theorem grid_bounds (hs : 1 ≤ s) (hn : 1000*mesh s ≤ n) (K : ℕ) :
    0 < stepSize n s ∧ 0 < cellSize n s ∧ n ≤ s*cellSize n s ∧
    1000 * (s*cellSize n s) ≤ 1001*n ∧ K*n ≤ stepSize n s * (K*mesh s) := by
  have hm : 1 ≤ mesh s := by unfold mesh; omega
  have h := ceil_bounds (show 1 ≤ n by omega) hm
  have e : s*cellSize n s = mesh s * stepSize n s := by
    unfold cellSize mesh
    ring
  have hc : mesh s * stepSize n s < n + mesh s := by
    have ht := h.2.1
    rw [Nat.mul_sub,Nat.mul_one] at ht
    unfold stepSize
    omega
  rw [e]
  refine ⟨h.1,Nat.mul_pos (by decide) h.1,h.2.2,?_,?_⟩
  · omega
  · calc
      K*n ≤ K*(mesh s*stepSize n s) := Nat.mul_le_mul_left _ h.2.2
      _ = _ := by ring

theorem low_repeat (hr : 2 ≤ r) (hk : r ≤ K) (hn : 1 ≤ n)
    (hq : r * blocks v (K*n) n ≤ K*n) :
    ∃ t, t+n ≤ K*n ∧ ¬Fresh v n t := by
  apply exists_repeat
  have ht : 2*n ≤ K*n := Nat.mul_le_mul_right _ (hr.trans hk)
  have ht' := Nat.mul_le_mul_right (blocks v (K*n) n) hr
  omega

theorem type_estimate {L h q : ℕ} (hn : 1 ≤ n) (hs : n ≤ s*h)
    (hl : g*(L-1) < n) (hk : r ≤ K) (hq : r*q ≤ K*n) :
    g*r*((q + 2*(L-1))/h) ≤ K*(g+2)*s := by
  have he : g*r*(q+2*(L-1)) ≤ K*(g+2)*n := by
    calc
      _ = g*(r*q) + 2*(r*(g*(L-1))) := by ring
      _ ≤ g*(K*n) + 2*(K*n) := Nat.add_le_add (Nat.mul_le_mul_left g hq)
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hk hl.le))
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < h by
    by_contra! hz
    have : h = 0 := by omega
    simp [this] at hs
    omega)
  rw [Nat.mul_assoc (g*r),Nat.mul_assoc (K*(g+2))]
  exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans
    (he.trans (Nat.mul_le_mul_left _ hs))

theorem parameter_count (hg : 2 ≤ g) (hr : 2 ≤ r) (hk : r ≤ K)
    (hs : 1 ≤ s) (hn : 1000*mesh s ≤ n) (hq : r * blocks v (K*n) n ≤ K*n) :
    ∃ S w, Tiles (K*n) (cellSize n s) S w ∧
      g*r*types v S w ≤ K*(g+2)*s + g*r*(2*(g*K)) ∧
      S.card ≤ K*s+2*(g*K) ∧ rests S (stepSize n s) ≤ 2*(g*K) := by
  have hn' : 1 ≤ n := by unfold mesh at hn; omega
  obtain ⟨_,hh,hlo,_,_⟩ := grid_bounds hs hn K
  obtain ⟨hL,hl,hu⟩ := ceil_bounds hn' (show 1 ≤ g by omega)
  have h2 : 2*ceilQuot n g ≤ n+1 := by
    have := Nat.mul_le_mul_right (ceilQuot n g-1) hg
    omega
  have hJ : K*n ≤ g*K*ceilQuot n g :=
    (Nat.mul_le_mul_left K hu).trans_eq (by ring)
  have hd : stepSize n s ∣ cellSize n s := dvd_mul_left _ _
  obtain ⟨S,w,ht,d,m,p⟩ := copy hL h2 (low_repeat hr hk hn' hq) hh hd hJ
  refine ⟨S,w,ht,?_,?_,p⟩
  · apply le_trans (Nat.mul_le_mul_left (g*r) d)
    rw [Nat.mul_add]
    exact Nat.add_le_add_right (type_estimate hn' hlo hl hk hq) _
  · have e : K*n/cellSize n s ≤ K*s := by
      apply Nat.le_of_mul_le_mul_right _ hh
      rw [Nat.mul_assoc K]
      exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ hlo)
    exact m.trans (Nat.add_le_add_right e _)

end EBlocks
