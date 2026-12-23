module
public import EBlocks.GeneralSupply
@[expose] public section
noncomputable section
namespace EBlocks
open Matrix Finset Module Submodule Real
open scoped Classical
variable {α γ : Type} [Fintype α] [Fintype γ] {W j k N b r : ℕ} {H T : ℝ}
  {S : Finset ℕ} {w : ℕ → ℕ}

variable {ξ : ℝ} {P h : ℕ}

def tokens (ξ : ℝ) (b : ℕ) (S : Finset ℕ) (w : ℕ → ℕ) :=
  S.image (label (digit b ξ) w)

def wordEntry (ξ : ℝ) (b r W j k : ℕ) (S : Finset ℕ) (w : ℕ → ℕ) :=
  monoValue (W := W) (j := j) (k := k) (shift b r)
    (fun i : tokens ξ b S w => wordValue b i.val)
    (fun l : residues r S => shift b l.val)

theorem entry_bounds (hb : 2 ≤ b) :
    (∀ i : tokens ξ b S w, |wordValue b i.val| ≤ 1) ∧
    (∀ l : residues r S, |shift b l.val| ≤ 1) := by
  constructor
  · intro i
    obtain ⟨z,_,hz⟩ := mem_image.mp i.property
    rw [← hz]
    have hv := word_unit hb (valid hb ξ) w z
    exact (abs_of_nonneg hv.1).le.trans hv.2
  · intro l
    rw [abs_of_nonneg (shift_unit hb _).1]
    exact (shift_unit hb _).2

theorem entry_den (hb : 2 ≤ b) (hr : 0 < r) (ht : Tiles P h S w)
    (u : Labels (tokens ξ b S w) (residues r S) W j k) (hu : u.1.val < B) :
    Den b (h*j+r*(k+B)) (wordEntry ξ b r W j k S w u) ∧ |wordEntry ξ b r W j k S w u| ≤ 1 := by
  obtain ⟨hy,hx⟩ := entry_bounds (ξ := ξ) (r := r) (S := S) (w := w) hb
  constructor
  · rw [wordEntry,monoValue,Nat.mul_add r,mul_comm (_ ^ _),mul_assoc]
    refine (Den.prod _ _ _ ?_ u.2.1.property).mul ((Den.prod _ _ _ ?_ u.2.2.property).mul
      (((shift_den hb le_rfl).pow u.1.val).pad (Nat.mul_le_mul_left r hu.le)))
    · intro i _
      obtain ⟨x,hx',he⟩ := mem_image.mp i.property
      rw [← he]
      exact word_den hb ht _ hx'
    · intro i _
      obtain ⟨x,_,he⟩ := mem_image.mp i.property
      rw [← he]
      exact shift_den hb (Nat.mod_lt x hr).le
  · apply (mono_bound (shift b r) _ _ u hy hx).trans
    rw [abs_of_nonneg (shift_unit hb r).1]
    exact pow_le_one₀ (shift_unit hb r).1 (shift_unit hb r).2


abbrev Indices (ξ : ℝ) (b r W j k : ℕ) (S : Finset ℕ) (w : ℕ → ℕ) :=
  Labels (tokens ξ b S w) (residues r S) W j k

def tile (u : Indices ξ b r W j k S w) (l : ℕ) : Option (Indices ξ b r W j k S w) :=
  if hl : l ∈ S then
    if h : u.1.val+l/r < W then
      some (⟨_,h⟩,raisePower ⟨label (digit b ξ) w l,mem_image_of_mem _ hl⟩ u.2.1,
        raisePower ⟨l%r,mem_image_of_mem _ hl⟩ u.2.2)
    else none
  else none

def multiplier (ξ : ℝ) (b r W j k : ℕ) (S : Finset ℕ) (w : ℕ → ℕ) :
    Matrix (Indices ξ b r W j k S w) (Indices ξ b r W j k S w) ℤ :=
  Matrix.of fun i j => counts S (tile j) i

theorem tile_error (hb : 2 ≤ b) (ht : Tiles P h S w) (hw : P ≤ r*W) (hm : S.card ≤ W)
    (u : Indices ξ b r W j k S w) (hy' : mass u.2.1 < j) (hx' : mass u.2.2 < k) :
    let v := wordEntry ξ b r W j k S w
    |(∑ i, (multiplier ξ b r W j k S w i u:ℝ)*v i) - Int.fract ξ * v u| ≤
        (W+1:ℝ)*exp (-(P*log (b:ℝ))) := by
  let v := digit b ξ
  let y : tokens ξ b S w → ℝ := fun i => wordValue b i.val
  let x : residues r S → ℝ := fun i => shift b i.val
  let z := (∏ i, y i ^ u.2.1.val i) * ∏ l, x l ^ u.2.2.val l
  obtain ⟨hy,hx⟩ := entry_bounds (ξ := ξ) (r := r) (S := S) (w := w) hb
  have hz : |z| ≤ 1 := by
    unfold z
    rw [abs_mul,abs_prod,abs_prod]
    apply unit_product _ (by positivity)
    · exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i))
    · exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hy i))
  have ef : ∑ l ∈ S, (tile u l).elim 0 (wordEntry ξ b r W j k S w) = trunc b r W u.1.val v S w z := by
    apply sum_congr rfl
    intro l hl
    unfold tile
    rw [dite_eq_left hl]
    by_cases h : u.1.val+l/r < W
    · rw [dite_eq_left h,ite_eq_left h]
      simp only [Option.elim_some,wordEntry,monoValue,eval_raise _ _ hy',eval_raise _ _ hx']
      unfold z x y
      ring
    · rw [dite_eq_right h,ite_eq_right h]; rfl

  dsimp only
  rw [abs_sub_comm,multiplier]
  simp only [of_apply,counts_eval,ef]
  exact (trunc_error hb ht hw ξ u.1.val hz).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hm 1) (exp_pos _).le)

end EBlocks
