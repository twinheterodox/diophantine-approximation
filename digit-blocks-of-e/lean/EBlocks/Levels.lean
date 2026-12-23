module
public import EBlocks.Letters
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module Submodule Real
open scoped Classical
variable {W B : ℕ} {L V : Type} [AddCommGroup V] [Module ℚ V]

def level (a : Fin W × L → V) (s : ℕ) : Submodule ℚ V :=
  span ℚ (a '' {u | u.1.val < s})

theorem level_zero (a : Fin W × L → V) : level a 0 = ⊥ := by simp [level]

theorem level_orbit (a : Fin W × L → V) (f : V →ₗ[ℚ] V)
    (hf : ∀ (i : Fin W) (l : L) (h : i.val+1 < W), f (a (i,l)) = a (⟨i.val+1,h⟩,l))
    (s : ℕ) (hs : s ≤ W) : level a s = orbit (level a 1) f s := by
  induction s with
  | zero => rw [orbit,level_zero]
  | succ s ih =>
    rw [orbit.eq_2,← ih (by omega),level,level,level,Submodule.map_span,← span_union]
    congr 1
    ext v
    constructor
    · rintro ⟨⟨⟨i,hi⟩,l⟩,h,rfl⟩
      change i < s+1 at h
      cases i with
      | zero => exact Or.inl ⟨_,show 0 < 1 by decide,rfl⟩
      | succ i =>
        let j : Fin W := ⟨i,by omega⟩
        exact Or.inr ⟨_,⟨(j,l),show i < s by omega,rfl⟩,hf j l hi⟩
    · rintro (⟨u,h,rfl⟩|⟨_,⟨⟨i,l⟩,h,rfl⟩,rfl⟩)
      · exact ⟨u,show u.1.val < s+1 from lt_of_lt_of_le (show u.1.val < 1 from h) (Nat.succ_pos s),rfl⟩
      · change i.val < s at h
        exact ⟨_,show i.val+1 < s+1 by omega,(hf i l (by omega)).symm⟩

variable {α γ : Type} [Fintype α] [Fintype γ] {j k : ℕ}

def coordinate {ι : Type} [Fintype ι] (v : ι → ℝ) (T H : ℝ) (u : ι) :=
  (relations v T H).mkQ (Pi.single u 1)

def profile (v : Labels α γ W j k → ℝ) (T H : ℝ) (s : ℕ) : ℝ :=
  finrank ℚ (level (coordinate v T H) s)

theorem shift_profile {N : ℕ} {H T t : ℝ} {y : α → ℝ} {x : γ → ℝ}
    (ht : |t| ≤ 1) (he : |t|^W ≤ exp (-T)) (hy : ∀ i, |y i| ≤ 1) (hx : ∀ l, |x l| ≤ 1)
    (hn : 100 ≤ N) (hh : 1 ≤ H) (hn' : dimension W (Fintype.card α) (Fintype.card γ) j k ≤ N)
    (hT : 2*(N:ℝ)^2*H < T) (hb : 3*B = W) (hw : 10000 ≤ W)
    (hp : relations (monoValue (W := W) (j := j) (k := k) t y x) T H =
      relations (monoValue t y x) T ((N:ℝ)^64*H)) :
    let h := profile (W := W) (j := j) (k := k) (monoValue t y x) T H
    h 0 = 0 ∧ 0 < h B ∧ DecreasingSteps h W ∧
    (∑ i ∈ range W, h (i+1)) ≤ 1.501*W*h B := by
  let v := monoValue (W := W) (j := j) (k := k) t y x
  let a := coordinate v T H
  let h := profile v T H
  have hc := (labels_card α γ W j k).le.trans hn'
  obtain ⟨f,hf⟩ := letter_action hn hh hc hp _ _ (shift_acts ht he hy hx j k)
  have step (i : Fin W) (l : Powers α j × Powers γ k) (hi : i.val+1 < W) :
      f (a (i,l)) = a (⟨i.val+1,hi⟩,l) := by
    have eq := hf (i,l) (by simp)
    simpa [a,coordinate,tick,hi] using eq
  have eq (i : ℕ) (hi : i ≤ W) : h i = ranks (level a 1) f i := by
    unfold h profile ranks
    rw [level_orbit a f step i hi]
  have hz : h 0 = 0 := by simp [h,profile,level_zero]
  have hd : DecreasingSteps h W := by
    intro i m him hm
    rw [eq (m+1) hm,eq m hm.le,eq (i+1) (by omega),eq i (by omega)]
    exact orbit_decreasing _ _ W i m him hm
  refine ⟨hz,?_,hd,average_bound hd hz hb hw (by unfold profile; positivity)⟩
  let o : Labels α γ W j k := constantLabel (by omega) j k
  have hs : a o ≠ 0 := one_survives hn hh hc hT v o (constant_value t y x _ j k)
  have hm : a o ∈ level a B := subset_span ⟨o,show 0 < B by omega,rfl⟩
  have hne : Nontrivial (level a B) := ⟨⟨⟨a o,hm⟩,0,fun e => hs (congrArg Subtype.val e)⟩⟩
  change (0:ℝ) < (finrank ℚ (level a B) : ℝ)
  exact_mod_cast (Module.finrank_pos_iff.mpr hne : 0 < finrank ℚ (level a B))

end EBlocks
