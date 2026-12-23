module
public import EBlocks.WordBox
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
def sizeUnit (s d L : ℕ) := 10000 + 1000*mesh (800000*s) + d + L + s +
  (15*s*mesh (800000*s) + (4*s+1)*(813900*s) + (1000*s+1)*(500*(15*s)))

def threshold (s d L : ℕ) := 49 * (4*s+2) * sizeUnit s d L

variable {s d L C n m a b W : ℕ}

theorem threshold_pos (s d L : ℕ) : 0 < threshold s d L := by
  unfold threshold sizeUnit
  positivity

theorem pad_size (hc : 1 ≤ C) (hx : (threshold s d L:ℝ)*C ≤ log (log n)) :
    let u := 2 ^ (sizeUnit s d L*C)
    10000 ≤ u ∧ 1000*mesh (800000*s) ≤ n ∧ d+1 ≤ u ∧ L ≤ u ∧ s+1 ≤ u ∧
      exp (((u^(4*s+2):ℕ):ℝ)^49) ≤ n := by
  let e := sizeUnit s d L*C
  have hu : sizeUnit s d L ≤ e := Nat.le_mul_of_pos_right _ hc
  have hpos : 0 < (threshold s d L:ℝ) := by exact_mod_cast threshold_pos _ _ _
  have hpos' : 0 < (threshold s d L:ℝ)*C := by positivity
  have hn : 2 ≤ n := by
    by_contra! h
    interval_cases n <;> norm_num at hx <;> linarith
  have h₁ : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have he : exp (((((2^e)^(4*s+2):ℕ)):ℝ)^49) ≤ n := by
    apply (le_log_iff_exp_le (by linarith : (0:ℝ) < n)).mp
    refine le_trans ?_ ((le_log_iff_exp_le (log_pos h₁)).mp hx)
    push_cast
    have he' : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    refine (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) he' e) _) _).trans ?_
    rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul]
    unfold e threshold
    push_cast
    exact le_of_eq (by congr 1; ring)
  have hbig := hu.trans (Nat.lt_two_pow_self (n := e)).le
  have hn' : 2^e ≤ n := by
    have h0 : (1:ℝ) ≤ ((2^e:ℕ):ℝ) := by exact_mod_cast (by positivity : 0 < 2^e)
    have h2 := le_self_pow₀ h0 (show 4*s+2 ≠ 0 by omega)
    have h3 := le_self_pow₀ (h0.trans h2) (show 49 ≠ 0 by decide)
    push_cast at he h2 h3
    have h4 := (h2.trans h3).trans ((le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)).trans he)
    exact_mod_cast h4
  unfold sizeUnit at hbig
  change 10000 ≤ 2^e ∧ _ ∧ _ ≤ 2^e ∧ _ ≤ 2^e ∧ _ ≤ 2^e ∧ _
  exact ⟨by omega,by omega,by omega,by omega,by omega,he⟩

theorem grid_dimension (ha : a ≤ 813900*s*C) (hb : b ≤ 500*(15*s*C)) (d L : ℕ) :
    dimension (15*s*C*mesh (800000*s)) a b (4*s*a) (1000*s*b) ≤ 2^(sizeUnit s d L*C) := by
  unfold dimension
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.choose_le_two_pow _ _))
    (Nat.choose_le_two_pow _ _)).trans ?_
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold sizeUnit
  linarith [Nat.zero_le ((10000+1000*mesh (800000*s)+d+L+s)*C),Nat.mul_le_mul_left (4*s+1) ha,Nat.mul_le_mul_left (1000*s+1) hb]

theorem grid_padding {u : ℕ} (hu : 10000 ≤ u) (hd : d+1 ≤ u) (hl : L ≤ u)
    (hs : s+1 ≤ u) (hm : m ≤ u) (hw : W ≤ u) :
    let N := u^(4*s+2)
    10000 ≤ N ∧ W ≤ N ∧ (d+1)*m ≤ N ∧ m*W+(W+1) ≤ u^4 ∧ (s+1)*L*(u^4)^s ≤ N := by
  have h2 : u^2 ≤ u^(4*s+2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : u ≤ u^(4*s+2) := (show u ≤ u^2 by nlinarith).trans h2
  refine ⟨hu.trans h1,hw.trans h1, (Nat.mul_le_mul hd hm).trans (by rwa [← pow_two]), ?_, ?_⟩
  · apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < u) (show 3 ≤ 4 by decide))
    nlinarith [Nat.mul_le_mul hm hw,show 2*u^2 ≤ u*u^2 from Nat.mul_le_mul_right _ (by omega)]
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hl)).trans
    rw [← pow_two,← pow_mul,← pow_add,add_comm]

end EBlocks
