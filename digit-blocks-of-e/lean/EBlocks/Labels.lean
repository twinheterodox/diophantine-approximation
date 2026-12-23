module
public import EBlocks.Preparation
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Real
open scoped Classical
variable {α γ : Type} [Fintype α] [Fintype γ]

abbrev Powers (α : Type) [Fintype α] (n : ℕ) := {p : α → ℕ // ∑ i, p i ≤ n}

def slack (α : Type) [Fintype α] (n : ℕ) :
    Powers α n ≃ {p : Option α → ℕ // ∑ i, p i = n} where
  toFun a := ⟨fun i => Option.elim i (n-∑ j, a.val j) a.val,by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel a.property⟩
  invFun b := ⟨fun i => b.val (some i),by
    have h := b.property
    rw [Fintype.sum_option] at h
    change ∑ j, b.val (some j) ≤ n
    exact (Nat.le_add_left _ _).trans_eq h⟩
  left_inv _ := rfl
  right_inv b := by
    ext i
    cases i with
    | some i => rfl
    | none =>
      have h := b.property
      rw [Fintype.sum_option] at h
      change n - (∑ j, b.val (some j)) = b.val none
      exact (congrArg (fun m => m - ∑ j, b.val (some j)) h.symm).trans (Nat.add_sub_cancel _ _)

def powerEquiv (α : Type) [Fintype α] (n : ℕ) :
    Powers α n ≃ Sym (Option α) n :=
  (slack α n).trans (Sym.equivNatSumOfFintype (Option α) n).symm

instance powersFintype (α : Type) [Fintype α] (n : ℕ) : Fintype (Powers α n) :=
  Fintype.ofEquiv _ (powerEquiv α n).symm

theorem powers_card (α : Type) [Fintype α] (n : ℕ) :
    Fintype.card (Powers α n) = (n+Fintype.card α).choose (Fintype.card α) := by
  rw [Fintype.card_congr (powerEquiv α n),Sym.card_sym_eq_choose,Fintype.card_option,
    show Fintype.card α + 1 + n - 1 = n+Fintype.card α by omega,
    ← Nat.choose_symm (Nat.le_add_left (Fintype.card α) n)]
  simp

abbrev Labels (α γ : Type) [Fintype α] [Fintype γ] (W j k : ℕ) :=
  Fin W × Powers α j × Powers γ k

theorem labels_card (α γ : Type) [Fintype α] [Fintype γ] (W j k : ℕ) :
    Fintype.card (Labels α γ W j k) = dimension W (Fintype.card α) (Fintype.card γ) j k := by
  rw [Fintype.card_prod,Fintype.card_prod,powers_card,powers_card,Fintype.card_fin,dimension,mul_assoc]

variable {W j k : ℕ}

def monoValue (t : ℝ) (y : α → ℝ) (x : γ → ℝ) (u : Labels α γ W j k) : ℝ :=
  t ^ (u.1:ℕ) * ((∏ i, y i ^ u.2.1.val i) * ∏ l, x l ^ u.2.2.val l)

theorem mono_bound (t : ℝ) (y : α → ℝ) (x : γ → ℝ) (u : Labels α γ W j k)
    (hy : ∀ i, |y i| ≤ 1) (hx : ∀ l, |x l| ≤ 1) :
    |monoValue t y x u| ≤ |t| ^ (u.1:ℕ) := by
  rw [monoValue,abs_mul,abs_pow]
  apply mul_le_of_le_one_right (by positivity)
  rw [abs_mul,abs_prod,abs_prod]
  apply unit_product _ (by positivity)
  · exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i))
  · exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun l _ => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hy l))

def constantLabel (hW : 0 < W) (j k : ℕ) : Labels α γ W j k :=
  (⟨0,hW⟩,⟨fun _ => 0,by simp⟩,⟨fun _ => 0,by simp⟩)

theorem constant_value (t : ℝ) (y : α → ℝ) (x : γ → ℝ) (hW : 0 < W) (j k : ℕ) :
    monoValue t y x (constantLabel hW j k) = 1 := by
  simp [constantLabel,monoValue]

end EBlocks
