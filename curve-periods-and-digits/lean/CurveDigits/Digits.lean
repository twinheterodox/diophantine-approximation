module
public import CurveDigits.Imports
@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter
open scoped Classical

abbrev Word := ℕ → ℕ

/-- Only entries before M are read. Overlaps are allowed. -/
def blocks {α : Type} (v : ℕ → α) (M n : ℕ) : ℕ :=
  ((range (M+1-n)).image (fun a (i : Fin n) => v (a+i.val))).card

def code (b : ℕ) (x : ℝ) (n : ℕ) := ⌊Int.fract x * (b : ℝ)^n⌋₊

/-- Fractional digits, with terminating expansions at radix rationals. -/
def digit (b : ℕ) (x : ℝ) : Word := fun i => code b x (i+1) - b * code b x i

def value (b : ℕ) (v : Word) (M : ℕ) : ℝ :=
  ∑ a ∈ range M, (v a : ℝ) * ((b : ℝ)⁻¹)^(a+1)

def alphabet (b : ℕ) (v : Word) := ∀ i, v i < b

def errors (u v : Word) (n M : ℕ) := (Ico n M).filter fun i => u i ≠ v i

def Simple (b : ℕ) (C : ℝ) (M : ℕ) (v : Word) : Prop :=
  alphabet b v ∧ ∀ n, 1 ≤ n → n ≤ M → (blocks v M n : ℝ) ≤ C * n

def LinearWord (b : ℕ) (x : ℝ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ M n, 1 ≤ n → blocks (digit b x) M n ≤ C*n

def Editable (b : ℕ) (x : ℝ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ M : ℕ in atTop, ∃ v, Simple b C M v ∧
    ((errors (digit b x) v 0 M).card : ℝ) ≤ C * Real.log M

def generators (P : ℕ → ℝ → Prop) : Set ℂ :=
  {z | ∃ x : ℝ, z = x ∧ ∃ b, 2 ≤ b ∧ P b x}

theorem code_step {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (i : ℕ) :
    b * code b x i ≤ code b x (i+1) ∧ code b x (i+1) < b * code b x i + b := by
  have hp : (0 : ℝ) ≤ b := by positivity
  have nn (n : ℕ) := mul_nonneg (Int.fract_nonneg x) (pow_nonneg hp n)
  unfold code
  constructor
  · apply Nat.le_floor
    push_cast
    rw [pow_succ,mul_comm (b : ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (nn _)) hp
  · rw [Nat.floor_lt (nn _)]
    push_cast
    have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (Int.fract x * (b : ℝ)^i))
      (show (0 : ℝ) < b by positivity)
    rw [pow_succ]
    linarith

theorem valid {b : ℕ} (hb : 2 ≤ b) (x : ℝ) : alphabet b (digit b x) := by
  intro i
  unfold digit
  have := (code_step hb x i).2
  omega

theorem digits_value {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (M : ℕ) :
    value b (digit b x) M = (code b x M : ℝ) * ((b : ℝ)⁻¹)^M := by
  unfold value
  induction M with
  | zero =>
    have h : code b x 0 = 0 := by
      simp [code, Nat.floor_eq_zero.mpr (Int.fract_lt_one x)]
    simp [h]
  | succ n ih =>
    rw [sum_range_succ,ih,digit,Nat.cast_sub (code_step hb x n).1,Nat.cast_mul,pow_succ]
    have h : (b : ℝ) ≠ 0 := by positivity
    field_simp
    ring

theorem digits_tail {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (M : ℕ) :
    |value b (digit b x) M - Int.fract x| ≤ ((b : ℝ)⁻¹)^M := by
  rw [digits_value hb, inv_pow, abs_le]
  have hn := Nat.floor_le (mul_nonneg (Int.fract_nonneg x)
    (show 0 ≤ (b : ℝ)^M by positivity))
  have hl := Nat.lt_floor_add_one (Int.fract x * (b : ℝ)^M)
  have hp : 0 < (b : ℝ)^M := by positivity
  unfold code
  rw [mul_comm (Int.fract x)] at hn hl ⊢
  constructor <;> field_simp <;> linarith

theorem value_bounds {b : ℕ} (hb : 2 ≤ b) {v : Word} (hv : alphabet b v) (M : ℕ) :
    0 ≤ value b v M ∧ value b v M ≤ 1 - ((b : ℝ)⁻¹)^M := by
  unfold value
  constructor
  · positivity
  induction M with
  | zero => simp
  | succ n ih =>
    have h : (v n : ℝ) + 1 ≤ b := by exact_mod_cast hv n
    have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ ((b : ℝ)⁻¹)^(n+1) by positivity)
    have he : (b : ℝ) * ((b : ℝ)⁻¹)^(n+1) = ((b : ℝ)⁻¹)^n := by
      rw [pow_succ]
      have : (b : ℝ) ≠ 0 := by positivity
      field_simp
    rw [sum_range_succ]
    linarith

theorem value_code (b : ℕ) (hb : 2 ≤ b) (v : Word) (n : ℕ) :
    ∃ t : ℤ, value b v n * (b : ℝ)^n = t := by
  unfold value
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t*b+v n,?_⟩
    rw [sum_range_succ,add_mul, inv_pow, mul_assoc (v n : ℝ), inv_mul_cancel₀ (by positivity),
      pow_succ,← mul_assoc, ht]
    push_cast
    ring

theorem value_tail {b : ℕ} (hb : 2 ≤ b) {v : Word} (hv : alphabet b v) {n M : ℕ} (hn : n ≤ M) :
    |value b v M - value b v n| ≤ ((b : ℝ)⁻¹)^n := by
  have he : value b v M - value b v n =
      value b (fun i => v (n+i)) (M-n) * ((b : ℝ)⁻¹)^n := by
    unfold value
    conv_lhs => lhs; rw [← Nat.add_sub_of_le hn, sum_range_add]
    rw [add_sub_cancel_left,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [show n+i+1 = i+1+n by omega,pow_add,mul_assoc]
  rw [he]
  have hv' := value_bounds hb (v := fun i => v (n+i)) (fun i => hv _) (M-n)
  rw [abs_of_nonneg (mul_nonneg hv'.1 (by positivity))]
  exact mul_le_of_le_one_left (by positivity)
    (hv'.2.trans (sub_le_self _ (by positivity)))
end CurveDigits
