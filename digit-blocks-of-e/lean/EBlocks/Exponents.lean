module
public import EBlocks.Levels
public import EBlocks.Cap
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Order.Prod.Lex.Basic
@[expose] public section
noncomputable section
namespace EBlocks
open Finset
open scoped Classical

variable {α : Type} [Fintype α] {j : ℕ}

def mass (a : Powers α j) := ∑ i, a.val i
def unitExp (i : α) : α → ℕ := fun l => if l = i then 1 else 0

def raisePower (i : α) (a : Powers α j) : Powers α j :=
  if h : mass a < j then
    ⟨a.val + unitExp i, by simpa [Pi.add_apply,sum_add_distrib,unitExp,mass] using h⟩
  else a

def lowerPower (i : α) (a : Powers α j) : Powers α j :=
  ⟨a.val - unitExp i,le_trans (sum_le_sum (fun l _ => Nat.sub_le (a.val l) (unitExp i l))) a.property⟩

theorem raised (i : α) (a : Powers α j) (h : mass a < j) :
    (raisePower i a).val = a.val + unitExp i ∧ mass (raisePower i a) = mass a+1 := by
  rw [raisePower,dite_eq_left h]
  simp [mass,unitExp,sum_add_distrib]

theorem lowered (i : α) (a : Powers α j) (h : 0 < a.val i) :
    mass (lowerPower i a) < j ∧ a.val i = (lowerPower i a).val i + 1 ∧
    raisePower i (lowerPower i a) = a := by
  have he : (lowerPower i a).val + unitExp i = a.val := by
    ext l
    by_cases hl : l = i
    · subst l; simp [lowerPower,unitExp,Nat.sub_add_cancel h]
    · simp [lowerPower,unitExp,hl]
  have hm : mass (lowerPower i a) + 1 = mass a := by
    have := congrArg (fun b => ∑ l : α, b l) he
    simpa [mass,unitExp,sum_add_distrib] using this
  have ha : mass a ≤ j := a.property
  have hp : mass (lowerPower i a) < j := by omega
  exact ⟨hp,by simpa [unitExp] using congrFun he.symm i,
    Subtype.ext ((raised i _ hp).1.trans he)⟩

theorem eval_raise (i : α) (a : Powers α j) (h : mass a < j) (y : α → ℝ) :
    (∏ l, y l ^ (raisePower i a).val l) = (∏ l, y l ^ a.val l) * y i := by
  rw [(raised i a h).1]
  simp only [Pi.add_apply,pow_add,prod_mul_distrib]
  congr 1
  rw [prod_eq_single i]
  · simp [unitExp]
  · intro l _ hl; simp [unitExp,hl]
  · simp

end EBlocks
