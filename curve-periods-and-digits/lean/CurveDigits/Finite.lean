module
public import CurveDigits.Scales
@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter IntermediateField CurveDigits.Frame
open scoped Classical
variable {ι : Type} [Fintype ι] {F : Periods}

def family (x : ι → ℝ) := Set.range fun i => (x i : ℂ)

/-- Arbitrarily large block lengths and prefix-to-block ratios simultaneously. -/
def CommonBlocks (b : ι → ℕ) (x : ι → ℝ) :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ N : ℕ, ∃ n M : ℕ, N ≤ n ∧ N*n ≤ M ∧
    ∀ i, blocks (digit (b i) (x i)) M n ≤ C*n

def CommonEdits (b : ι → ℕ) (x : ι → ℝ) :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧ ∀ i, ∃ v, Simple (b i) C M v ∧
    ((errors (digit (b i) (x i)) v 0 M).card : ℝ) ≤ C * Real.log M

theorem joint (ar : Arithmetic F) (fac : Factors) (b : ι → ℕ) (x : ι → ℝ)
    (hb : ∀ i, 2 ≤ b i) (n M : ℕ → ℕ) (hn : ∀ k, k+2 ≤ n k) (hm : ∀ k, (k+2)*n k ≤ M k)
    (C : ℕ) (hc : 1 ≤ C) (v : ℕ → ι → Word) (hv : ∀ k i, alphabet (b i) (v k i))
    (h : ∀ k i, blocks (v k i) (M k) (n k) ≤ C*n k)
    (sp : ∀ i, Sparse (digit (b i) (x i)) (fun k => v k i) n) :
    ∃ w : Frame, w.Subspace F ∧ ∀ i, w.Good (w.c (x i)) := by
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  have t : Tendsto n atTop atTop := tendsto_atTop_mono (f := id)
    (fun k => le_trans (Nat.le_add_right k 2) (hn k)) tendsto_id
  obtain ⟨w,st,⟨r⟩⟩ := ar B n t
  have many : Many n M := by
    intro L
    filter_upwards [eventually_ge_atTop L] with k hk
    exact le_trans (Nat.mul_le_mul_right _ (by omega : L ≤ k+2)) (hm k)
  exact ⟨w,st, fun i => realize r fac (x i) (hb i) (hB (Set.mem_range_self i)) many
    (fun k => by have := hn k; omega) (fun k => le_trans
      (Nat.le_mul_of_pos_left _ (by omega : 0 < k+2)) (hm k)) C hc (fun k => v k i)
      (fun k => hv k i) (fun k => h k i) (sp i)⟩

theorem fromBlocks (ar : Arithmetic F) (fac : Factors) (b : ι → ℕ) (x : ι → ℝ)
    (hb : ∀ i, 2 ≤ b i) (h : CommonBlocks b x) :
    ∃ w : Frame, w.Subspace F ∧ ∀ i, w.Good (w.c (x i)) := by
  obtain ⟨C,hc,good⟩ := h
  choose n M hn hm h using fun k : ℕ => good (k+2)
  exact joint ar fac b x hb n M hn hm C hc (fun _ i => digit (b i) (x i))
    (fun _ i => valid (hb i) (x i)) h (fun _ _ _ => ⟨0, by simp [errors]⟩)

theorem fromEdits (ar : Arithmetic F) (fac : Factors) (b : ι → ℕ) (x : ι → ℝ)
    (hb : ∀ i, 2 ≤ b i) (h : CommonEdits b x) :
    ∃ w : Frame, w.Subspace F ∧ ∀ i, w.Good (w.c (x i)) := by
  obtain ⟨C,hc,good⟩ := h
  choose M big goodM using fun k : ℕ => good (2^(4*(k+2)))
  choose v hv he using goodM
  choose n hn hm bound using fun k => chooseScale (fun i => digit (b i) (x i)) (v k) C (M k) k
    (big k) (he k)
  refine joint ar fac b x hb n M hn hm C hc v (fun k i => (hv k i).1) ?_ ?_
  · intro k i
    have lo := hn k
    have hi := (Nat.le_mul_of_pos_left _ (by omega : 0 < k+2)).trans (hm k)
    exact_mod_cast (hv k i).2 (n k) (by omega) hi
  intro i L _
  refine ⟨(8*(Fintype.card ι*C)+1)*L, ?_⟩
  filter_upwards [eventually_ge_atTop L] with k hk
  exact bound k i L ((Nat.mul_le_mul_right _ (by omega : L ≤ k+2)).trans (hm k))

theorem finite_blocks (ar : Arithmetic F) (fac : Factors) (b : ι → ℕ) (x : ι → ℝ)
    (hb : ∀ i, 2 ≤ b i) (h : CommonBlocks b x) :
    F.LinearDisjoint (adjoin ℚ (family x)) := by
  obtain ⟨w,st,hw⟩ := fromBlocks ar fac b x hb h
  apply Frame.disjoint
  intro T ht
  refine ⟨w,st,fun t h' => ?_⟩
  obtain ⟨i,rfl⟩ := ht h'
  exact hw i

theorem finite_edits (ar : Arithmetic F) (fac : Factors) (b : ι → ℕ) (x : ι → ℝ)
    (hb : ∀ i, 2 ≤ b i) (h : CommonEdits b x) :
    F.LinearDisjoint (adjoin ℚ (family x)) := by
  obtain ⟨w,st,hw⟩ := fromEdits ar fac b x hb h
  apply Frame.disjoint
  intro T ht
  refine ⟨w,st,fun t h' => ?_⟩
  obtain ⟨i,rfl⟩ := ht h'
  exact hw i
end CurveDigits
