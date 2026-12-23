module
public import EBlocks.Labels
public import EBlocks.Descend
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module Submodule Real Matrix
open scoped Classical
variable {ι : Type} [Fintype ι]

def letter (g : ι → ι) (p : ι → Prop) : Matrix ι ι ℤ :=
  Matrix.of fun i j => if p j ∧ g j = i then 1 else 0

theorem letter_acts (g : ι → ι) (p : ι → Prop) {t T : ℝ} {v : ι → ℝ} {S : Set ι}
    (ht : |t| ≤ 1) (hg : ∀ j ∉ S, p j → v (g j) = t*v j)
    (he : ∀ j ∉ S, ¬p j → |t*v j| ≤ exp (-T)) : acts (letter g p) v t T S := by
  refine ⟨ht,fun i j => ?_,fun j hj => ?_⟩
  · unfold letter; rw [of_apply]; split <;> norm_num
  · by_cases h : p j
    · simp [letter,h,ite_mul,hg j hj h,(exp_pos _).le]
    · simpa [letter,h] using he j hj h

theorem letter_action {N : ℕ} {H T t : ℝ} (hn : 100 ≤ N) (hh : 1 ≤ H)
    (hn' : Fintype.card ι ≤ N) {v : ι → ℝ} {S : Set ι}
    (hp : relations v T H = relations v T ((N:ℝ)^64*H)) (g : ι → ι) (p : ι → Prop)
    (ha : acts (letter g p) v t T S) :
    ∃ f : Module.End ℚ ((ι → ℚ) ⧸ relations v T H), ∀ j ∉ S,
      f ((relations v T H).mkQ (Pi.single j 1)) =
        if p j then (relations v T H).mkQ (Pi.single (g j) 1) else 0 := by
  obtain ⟨f,hf⟩ := descend hn hh hn' hp ha
  refine ⟨f,fun j hj => ?_⟩
  rw [hf _ (by intro i hi; simp [show i ≠ j by rintro rfl; contradiction])]
  have he : (letter g p).map (Int.castRingHom ℚ) *ᵥ Pi.single j 1 =
      if p j then Pi.single (g j) 1 else 0 := by
    ext i
    by_cases h : p j <;> simp [letter,h,Pi.single_apply,eq_comm]
  rw [he]
  split <;> simp

variable {α γ : Type} [Fintype α] [Fintype γ] {W j k : ℕ}

def tick (u : Labels α γ W j k) : Labels α γ W j k :=
  if h : u.1.val+1 < W then (⟨u.1.val+1,h⟩,u.2) else u

theorem shift_acts {t T : ℝ} {y : α → ℝ} {x : γ → ℝ} (ht : |t| ≤ 1)
    (he : |t|^W ≤ exp (-T)) (hy : ∀ i, |y i| ≤ 1) (hx : ∀ l, |x l| ≤ 1)
    (j k : ℕ) :
    acts (letter (tick (α := α) (γ := γ) (W := W) (j := j) (k := k))
      (fun u => u.1.val+1 < W)) (monoValue t y x) t T ∅ := by
  apply letter_acts _ _ ht
  · intro u _ hu
    simp [tick,hu,monoValue,pow_succ]
    ring
  · intro u _ hu
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (mono_bound t y x u hy hx) (abs_nonneg _)).trans
    rw [← pow_succ',show u.1.val+1 = W by omega]
    exact he

end EBlocks
