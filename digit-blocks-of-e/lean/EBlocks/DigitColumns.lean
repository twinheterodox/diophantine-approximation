module
public import EBlocks.TruncatedColumn
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module Submodule Real
open scoped Classical
variable {α γ : Type} [Fintype α] [Fintype γ] {W j k N b r : ℕ} {H T : ℝ}
  {S : Finset ℕ} {w : ℕ → ℕ}

theorem high_entries {t : ℝ} {y : α → ℝ} {x : γ → ℝ} (hh : 1 ≤ H)
    (ht : |t| ≤ 1) (he : |t|^W ≤ exp (-T)) (hy : ∀ i, |y i| ≤ 1) (hx : ∀ l, |x l| ≤ 1)
    (s : ℕ) (u : Labels α γ W j k) (hu : s ≤ u.1.val) :
    Pi.single u 1 ∈ admissible (monoValue t y x) N H ((s:ℝ)*T/W) := by
  have hw : 0 < W := u.1.pos
  have hb : |t|^s ≤ exp (-((s:ℝ)*T/W)) := by
    apply le_of_pow_le_pow_left₀ hw.ne' (exp_pos _).le
    rw [← pow_mul,mul_comm s,pow_mul,← exp_nat_mul]
    apply (pow_le_pow_left₀ (by positivity) he s).trans
    rw [← exp_nat_mul]
    apply le_of_eq
    congr 1
    field_simp
  have h := (mono_bound t y x u hy hx).trans
    ((pow_le_pow_of_le_one (abs_nonneg _) ht hu).trans hb)
  have h' := high_column (N := N) _ u hh h
  convert h' using 2

def digitEntry (b r W j k : ℕ) (S : Finset ℕ) (w : ℕ → ℕ) :=
  monoValue (W := W) (j := j) (k := k) (shift b r)
    (fun i : pieces b S w => wordValue b i.val)
    (fun l : residues r S => shift b l.val)

theorem entry_unit (hb : 2 ≤ b) :
    (∀ i : pieces b S w, |wordValue b i.val| ≤ 1) ∧
    (∀ l : residues r S, |shift b l.val| ≤ 1) := by
  constructor
  · intro i
    obtain ⟨z,_,hz⟩ := mem_image.mp i.property
    rw [← hz]
    have hv := word_unit hb (valid hb (exp 1)) w z
    exact (abs_of_nonneg hv.1).le.trans hv.2
  · intro l
    rw [abs_of_nonneg (shift_unit hb _).1]
    exact (shift_unit hb _).2

theorem low_entries (hb : 2 ≤ b) (hh : 1 ≤ H) (hw : 0 < W) (ht : 0 ≤ T)
    (hS : S.card ≤ N) (he : ∀ u : ℕ, ∀ z : ℝ, |z| ≤ 1 →
      |(exp 1-2)*(shift b r ^ u*z) - trunc b r W u (digit b (exp 1)) S w z| ≤
        (S.card+1:ℝ)*exp (-T))
    (s : ℕ) (hs : s ≤ W) (u : Labels (pieces b S w) (residues r S) W j k)
    (hu : u ∈ reduced (pieces b S w) (residues r S) W j k s) :
    Pi.single u 1 ∈ admissible (digitEntry b r W j k S w) N H ((s:ℝ)*T/W) := by
  let v := digit b (exp 1)
  let y : pieces b S w → ℝ := fun i => wordValue b i.val
  let x : residues r S → ℝ := fun i => shift b i.val
  let z := (∏ i, y i ^ u.2.1.val i) * ∏ l, x l ^ u.2.2.val l
  obtain ⟨hy,hx⟩ := entry_unit (r := r) (S := S) (w := w) hb
  have hz : |z| ≤ 1 := by
    unfold z
    rw [abs_mul,abs_prod,abs_prod]
    apply unit_product _ (by positivity)
    · exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i))
    · exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hy i))
  have hy' := (mem_filter.mp (mem_filter.mp hu).1).2
  have hx' := (mem_filter.mp hu).2
  let f (l : ℕ) : Option (Labels (pieces b S w) (residues r S) W j k) :=
    if hl : l ∈ S then
      if h : u.1.val+l/r < W then
        some (⟨_,h⟩,raisePower ⟨label v w l,mem_image_of_mem _ hl⟩ u.2.1,
          raisePower ⟨l%r,mem_image_of_mem _ hl⟩ u.2.2)
      else none
    else none
  have ef : ∑ l ∈ S, (f l).elim 0 (digitEntry b r W j k S w) = trunc b r W u.1.val v S w z := by
    apply sum_congr rfl
    intro l hl
    unfold f
    rw [dite_eq_left hl]
    by_cases h : u.1.val+l/r < W
    · rw [dite_eq_left h,ite_eq_left h]
      simp only [Option.elim_some,digitEntry,monoValue,eval_raise _ _ hy',eval_raise _ _ hx']
      unfold z x y
      ring
    · rw [dite_eq_right h,ite_eq_right h]; rfl
  have hd : (s:ℝ)*T/W ≤ T := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < W),mul_comm T]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ht
  have ht' := low_column (digitEntry b r W j k S w) u hh hd S hS f (by
    rw [ef]; exact he _ z hz)
  convert ht' using 2

end EBlocks
