module
public import EBlocks.Starts
@[expose] public section
noncomputable section
namespace EBlocks
open Finset
open scoped Classical

/-- A partition by left endpoints and lengths. -/
def Tiles (P h : ℕ) (S : Finset ℕ) (w : ℕ → ℕ) : Prop :=
  (∀ x ∈ S, 0 < w x ∧ w x ≤ h ∧ x + w x ≤ P) ∧
  ∀ z < P, ∃! x, x ∈ S ∧ x ≤ z ∧ z < x + w x

/-- A word label retains both the length and each letter. -/
def label {α : Type} (v : ℕ → α) (w : ℕ → ℕ) (x : ℕ) :=
  List.ofFn (window v (w x) x)

namespace Grid

def src (L : ℕ) (u : ℕ → ℕ) (x : ℕ) := u (x/L) + x%L

def cuts (P L h : ℕ) (u : ℕ → ℕ) :=
  (range P).filter fun x => x%L = 0 ∨ src L u x % h = 0

def width (P L h : ℕ) (u : ℕ → ℕ) (x : ℕ) :=
  min (P-x) (min (L-x%L) (h-src L u x % h))

variable {P L h x y k : ℕ} {u : ℕ → ℕ}

theorem slide {m : ℕ} (he : x%m + k < m) :
    (x+k)/m = x/m ∧ (x+k)%m = x%m+k := by
  have e : x+k = x%m+k + m*(x/m) := by
    have := Nat.mod_add_div x m
    omega
  have hm : 0 < m := by omega
  rw [e,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt he,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he,zero_add]
  exact ⟨rfl,rfl⟩

theorem back {m : ℕ} (hm : 0 < m) (he : k ≤ x%m) :
    (x-k)/m = x/m ∧ (x-k)%m = x%m-k := by
  have e : x-k = x%m-k + m*(x/m) := by
    have := Nat.mod_add_div x m
    omega
  have hr := Nat.mod_lt x hm
  have hl : x%m-k < m := by omega
  rw [e,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt hl,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,zero_add]
  exact ⟨rfl,rfl⟩

theorem src_add (u : ℕ → ℕ) (he : x%L + k < L) :
    src L u (x+k) = src L u x + k := by
  obtain ⟨hd,hr⟩ := slide he
  simp only [src,hd,hr,add_assoc]

theorem bounds (hL : 0 < L) (hh : 0 < h) (hx : x ∈ cuts P L h u) :
    0 < width P L h u x ∧ width P L h u x ≤ h ∧ x + width P L h u x ≤ P := by
  have hp := mem_range.mp (mem_filter.mp hx).1
  have := Nat.mod_lt x hL
  have := Nat.mod_lt (src L u x) hh
  unfold width
  omega

theorem interior (hy : y ∈ cuts P L h u) (hxy : x < y) :
    x + width P L h u x ≤ y := by
  by_contra! he
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hxy.le
  unfold width at he
  have hl : x%L+k < L := by omega
  have hr : src L u x % h + k < h := by omega
  have cut := (mem_filter.mp hy).2
  rw [(slide hl).2,src_add u hl,(slide hr).2] at cut
  omega

theorem tiles (P : ℕ) (u : ℕ → ℕ) (hL : 0 < L) (hh : 0 < h) :
    Tiles P h (cuts P L h u) (width P L h u) := by
  refine ⟨fun _ => bounds hL hh,?_⟩
  intro z hz
  let k := min (z%L) (src L u z % h)
  have hk : k ≤ z%L := min_le_left _ _
  have hk' : k ≤ src L u z % h := min_le_right _ _
  have hkz := hk.trans (Nat.mod_le z L)
  have hks := hk'.trans (Nat.mod_le _ h)
  obtain ⟨hd,hr⟩ := back hL hk
  have hs : src L u (z-k) = src L u z - k := by
    unfold src
    rw [hd,hr,Nat.add_sub_assoc hk]
  have hu := (back hh hk').2
  have hc : z-k ∈ cuts P L h u := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [hr,hs,hu]
    unfold k
    omega
  have hi : z < z-k + width P L h u (z-k) := by
    unfold width
    rw [hr,hs,hu]
    have := Nat.mod_lt z hL
    have := Nat.mod_lt (src L u z) hh
    omega
  refine ⟨z-k,⟨hc,by omega,hi⟩,?_⟩
  rintro y ⟨hy,hyz,hy'⟩
  rcases lt_trichotomy y (z-k) with lt|eq|gt
  · have := interior hc lt
    omega
  · exact eq
  · have := interior hy gt
    omega

end Grid
end EBlocks
