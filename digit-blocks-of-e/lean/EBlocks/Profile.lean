module
public import EBlocks.BoxCap
public import EBlocks.Height
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module Real
open scoped Classical
variable {α γ : Type} [Fintype α] [Fintype γ] {W B j k : ℕ}

def Effective (v : Labels α γ W j k → ℝ) (T : ℝ) (B : ℕ) : Prop :=
  let N := dimension W (Fintype.card α) (Fintype.card γ) j k
  10000 ≤ N ∧ 10000 ≤ W ∧ 3*B = W ∧ exp ((N:ℝ)^49) ≤ T ∧
    ∃ i ≤ N, let H := heightAt N 64 i
             let h := profile v T H
             1 ≤ H ∧ 1000*(N:ℝ)^2*H ≤ T ∧
             relations v T H = relations v T ((N:ℝ)^64*H) ∧
             h 0 = 0 ∧ 0 < h B ∧ DecreasingSteps h W ∧
             (∑ s ∈ range W, h (s+1)) ≤ 1.501*W*h B ∧
             ∀ s, 749 * finrank ℚ (level (coordinate v T H) s) ≤
               1000 * finrank ℚ (space (coordinate v T H) (reduced α γ W j k s))

theorem effective_box {t T : ℝ} {y : α → ℝ} {x : γ → ℝ}
    (ht : |t| ≤ 1) (he : |t|^W ≤ exp (-T)) (hy : ∀ i, |y i| ≤ 1) (hx : ∀ l, |x l| ≤ 1)
    (hd : 0 < Fintype.card α) (hr : 0 < Fintype.card γ)
    (hj : j = 3*Fintype.card α) (hk : k = 1000*Fintype.card γ)
    (hb : 3*B = W) (hw : 10000 ≤ W)
    (hT : exp ((dimension W (Fintype.card α) (Fintype.card γ) j k:ℝ)^49) ≤ T) :
    Effective (monoValue (W := W) (j := j) (k := k) t y x) T B := by
  let N := dimension W (Fintype.card α) (Fintype.card γ) j k
  have hn : 10000 ≤ N := by
    have hy' := Nat.choose_pos (Nat.le_add_left (Fintype.card α) j)
    have hx' := Nat.choose_pos (Nat.le_add_left (Fintype.card γ) k)
    exact hw.trans ((Nat.le_mul_of_pos_right W hy').trans (Nat.le_mul_of_pos_right _ hx'))
  let v := monoValue (W := W) (j := j) (k := k) t y x
  obtain ⟨i,hi,hp⟩ := plateau v T N 64 (labels_card α γ W j k) (by omega)
  obtain ⟨hh,hc,_⟩ := height_budget hn hi hT
  have hn' : 100 ≤ N := by omega
  have hs : 2*(N:ℝ)^2*heightAt N 64 i < T := by
    have h : (10000:ℝ) ≤ N := by exact_mod_cast hn
    have hp' : 0 < (N:ℝ)^2*heightAt N 64 i := by positivity
    linarith
  obtain ⟨hz,hpos,hdec,havg⟩ := shift_profile ht he hy hx hn' hh le_rfl hs hb hw hp
  exact ⟨hn,hw,hb,hT,i,hi,hh,hc,hp,hz,hpos,hdec,havg,box_cap hy hx hn' hh le_rfl hd hr hj hk hp⟩

def pieces (b : ℕ) (S : Finset ℕ) (w : ℕ → ℕ) :=
  S.image (label (digit b (exp 1)) w)

def residues (a : ℕ) (S : Finset ℕ) := S.image (fun x => x%a)

def entries (b K n s : ℕ) (S : Finset ℕ) (w : ℕ → ℕ) :=
  let a := stepSize n s
  let d := types (digit b (exp 1)) S w
  let p := rests S a
  monoValue (W := K*mesh s) (j := 3*d) (k := 1000*p) (shift b a)
    (fun i : pieces b S w => wordValue b i.val)
    (fun l : residues a S => shift b l.val)

variable {b K n s : ℕ} {S : Finset ℕ} {w : ℕ → ℕ}

theorem ready_profile (hb : 2 ≤ b) (hk : 1 ≤ K) (hs : 1 ≤ s) (h : Ready b K n s S w) :
    Effective (entries b K n s S w) (((K*n:ℕ):ℝ)*log b) (third K s) := by
  obtain ⟨ht,_,_,_,_,he,_,_,hn,hn'⟩ := h
  have hnpos : 0 < n := by
    exact_mod_cast ((exp_pos _).trans_le hn' : (0:ℝ) < n)
  obtain ⟨z,⟨hz,_⟩,_⟩ := ht.2 0 (by positivity)
  have hp (a : ℕ) : |shift b a| ≤ 1 := by
    rw [abs_of_nonneg (shift_unit hb a).1]
    exact (shift_unit hb a).2
  have hd : 0 < Fintype.card (pieces b S w) := by
    rw [Fintype.card_coe]
    exact card_pos.mpr ((show S.Nonempty from ⟨z,hz⟩).image _)
  have hr : 0 < Fintype.card (residues (stepSize n s) S) := by
    rw [Fintype.card_coe]
    exact card_pos.mpr ((show S.Nonempty from ⟨z,hz⟩).image _)
  have htypes : types (digit b (exp 1)) S w = (pieces b S w).card := by
    unfold types pieces; congr! 2
  refine effective_box (hp _) ?_ ?_ (fun l => hp _) hd hr ?_ ?_ ?_ ?_ ?_
  · rw [abs_of_nonneg (shift_unit hb _).1]
    exact he
  · intro i
    obtain ⟨z,_,hz⟩ := mem_image.mp i.property
    rw [← hz]
    have hv := word_unit hb (valid hb (exp 1)) w z
    exact (abs_of_nonneg hv.1).le.trans hv.2
  · rw [Fintype.card_coe]; rw [htypes]
  · rw [Fintype.card_coe]; rfl
  · unfold third mesh; ring
  · unfold mesh
    exact (show 10000 ≤ 6291456*s by omega).trans (Nat.le_mul_of_pos_left _ hk)
  · rw [Fintype.card_coe,Fintype.card_coe]
    rw [← htypes]
    exact hn'.trans hn

end EBlocks
