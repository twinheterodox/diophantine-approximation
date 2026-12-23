module
public import EBlocks.Copy
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Real
open scoped Classical

def wordValue (b : ℕ) (l : List ℕ) : ℝ :=
  value b (fun i => l[i]?.getD 0) l.length

def shift (b a : ℕ) : ℝ := ((b : ℝ)⁻¹)^a

/-- Evaluation of the sum of products with one letter of each kind. -/
def products (b a : ℕ) (v : Word) (S : Finset ℕ) (w : ℕ → ℕ) : ℝ :=
  ∑ x ∈ S, (shift b a)^(x/a) * shift b (x%a) * wordValue b (label v w x)

variable {P h a b W : ℕ} {S : Finset ℕ} {w : ℕ → ℕ} {v : Word}

theorem Tiles.cover (ht : Tiles P h S w) :
    range P = S.biUnion fun x => Ico x (x+w x) := by
  ext z
  simp only [mem_range,mem_biUnion,mem_Ico]
  constructor
  · intro hz
    exact (ht.2 z hz).exists
  rintro ⟨x,hx,_,hz⟩
  exact lt_of_lt_of_le hz (ht.1 x hx).2.2

theorem Tiles.separate (ht : Tiles P h S w) :
    (S : Set ℕ).PairwiseDisjoint (fun x => Ico x (x+w x)) := by
  intro x hx y hy ne
  apply Finset.disjoint_left.mpr
  intro z hzx hzy
  have hz := lt_of_lt_of_le (mem_Ico.mp hzx).2 (ht.1 x hx).2.2
  exact ne ((ht.2 z hz).unique ⟨hx,mem_Ico.mp hzx⟩ ⟨hy,mem_Ico.mp hzy⟩)

theorem label_value (b : ℕ) (v : Word) (w : ℕ → ℕ) (x : ℕ) :
    wordValue b (label v w x) = value b (fun i => v (x+i)) (w x) := by
  unfold wordValue label value
  rw [List.length_ofFn]
  apply sum_congr rfl
  intro i hi
  have hl : i < (List.ofFn (window v (w x) x)).length := by
    simpa only [List.length_ofFn] using mem_range.mp hi
  dsimp only
  rw [List.getElem?_eq_getElem hl]
  simp [window]

theorem shift_decompose (b a x : ℕ) :
    shift b a ^ (x/a) * shift b (x%a) = shift b x := by
  unfold shift
  rw [← pow_mul,← pow_add,Nat.div_add_mod]

theorem eval_products (ht : Tiles P h S w) (b a : ℕ) (v : Word) :
    products b a v S w = value b v P := by
  unfold products value
  rw [ht.cover,sum_biUnion ht.separate]
  apply sum_congr rfl
  intro x _
  rw [shift_decompose,label_value,value,mul_sum]
  apply sum_bij' (fun i _ => x+i) (fun j _ => j-x)
  · simp
  · simp only [mem_range,mem_Ico]
    intros
    omega
  · simp
  · intro i hi
    exact Nat.add_sub_of_le (mem_Ico.mp hi).1
  · intro i _
    unfold shift
    rw [add_assoc,pow_add]
    ring

theorem shift_exp (hb : 2 ≤ b) (P : ℕ) : shift b P = exp (-(P*log (b : ℝ))) := by
  rw [shift,inv_pow,exp_neg,exp_nat_mul,exp_log (by positivity)]

theorem small_error (hb : 2 ≤ b) (x : ℝ) (ht : Tiles P h S w) (a : ℕ) :
    |Int.fract x - products b a (digit b x) S w| ≤ exp (-(P*log (b : ℝ))) := by
  rw [eval_products ht,abs_sub_comm,← shift_exp hb]
  exact digits_tail hb x P

theorem shift_unit (hb : 2 ≤ b) (a : ℕ) : 0 ≤ shift b a ∧ shift b a ≤ 1 := by
  have hu : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  exact ⟨by unfold shift; positivity,
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hu)⟩

theorem small_shift (hb : 2 ≤ b) (hW : P ≤ a*W) :
    shift b a ^ W ≤ exp (-(P*log (b : ℝ))) := by
  rw [← shift_exp hb,shift,shift,← pow_mul]
  have hu : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hu) hW

theorem small_exponent (ht : Tiles P h S w) (ha : 0 < a) (hW : P ≤ a*W)
    {x : ℕ} (hx : x ∈ S) : x/a < W := by
  rw [Nat.div_lt_iff_lt_mul ha,mul_comm]
  have := ht.1 x hx
  omega

theorem word_unit (hb : 2 ≤ b) (hv : alphabet b v) (w : ℕ → ℕ) (x : ℕ) :
    0 ≤ wordValue b (label v w x) ∧ wordValue b (label v w x) ≤ 1 := by
  rw [label_value]
  obtain ⟨lo,hi⟩ := value_bounds hb (v := fun i => v (x+i)) (fun i => hv _) (w x)
  exact ⟨lo,hi.trans (sub_le_self _ (by positivity))⟩

def Den (b r : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, x * (b : ℝ)^r = z

theorem Den.pad {x : ℝ} {r : ℕ} (hd : Den b r x) (he : r ≤ h) : Den b h x := by
  obtain ⟨z,hz⟩ := hd
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
  refine ⟨z*b^k,?_⟩
  rw [pow_add,← mul_assoc,hz]
  push_cast
  rfl

theorem word_den (hb : 2 ≤ b) (ht : Tiles P h S w) (v : Word) {x : ℕ} (hx : x ∈ S) :
    Den b h (wordValue b (label v w x)) := by
  rw [label_value]
  exact Den.pad (value_code b hb _ _) (ht.1 x hx).2.1

theorem shift_den (hb : 2 ≤ b) {r : ℕ} (hr : r ≤ a) : Den b a (shift b r) := by
  apply Den.pad _ hr
  refine ⟨1,?_⟩
  rw [shift,inv_pow,inv_mul_cancel₀ (by positivity),Int.cast_one]

end EBlocks
