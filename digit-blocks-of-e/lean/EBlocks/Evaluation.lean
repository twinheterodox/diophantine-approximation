module
public import EBlocks.Saving
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {M m : ℕ} {B T : ℝ}
  {G : Matrix ι ι ℤ} {a : ι → ℕ} {β : ι → ℝ}

def Allowed (G : Matrix ι ι ℤ) (a : ι → ℕ) (β : ι → ℝ) (m : ℕ) (B : ℝ)
    (x : Fin (orderAt (Fintype.card ι) m) × ι → ℤ) : Prop :=
  (∀ p, |(x p:ℝ)| ≤ exp (heightLimit (Fintype.card ι) m B)) ∧
    vanishMap G a β m (orderAt (Fintype.card ι) m) (fun i => (x i:ℚ)) = 0

theorem eq_zero {x : Fin (orderAt (Fintype.card ι) m) × ι → ℤ}
    (h : Allowed G a β m B x) (i : ι) (n : ℕ)
    (hn : n < vanishing (Fintype.card ι) m (β i)) : eqZ G a x i n = 0 := by
  have he : (eqZ G a x i n:ℚ) = 0 := by
    rw [cast_eqZ]
    exact congrFun h.2 ⟨i,n,hn⟩
  exact_mod_cast he

theorem small_evaluations (h : PadeData G a β B T) :
    ∃ m : ℕ, 64*Fintype.card ι^2 ≤ m ∧
      ∀ x, Allowed G a β m B x → ∀ d ≤ m, DualSmall G a β T (columnAt a x d) := by
  obtain ⟨hu,hb,ht,_,hg,ha,hw,_⟩ := h
  obtain ⟨m,hm,hl,hh,he⟩ := order_budget hu hb ht
  have hp : 0 < Fintype.card ι := by omega
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hM : 1 ≤ orderAt (Fintype.card ι) m := Nat.succ_le_of_lt (by unfold orderAt; positivity)
  refine ⟨m,hm,fun x hx d hd i => ?_⟩
  apply scaled_small hu hb (le_trans (by positivity) ht) (hw i) hd hM hl hh he
  exact eval_bound hp hg ha hx.1 hM i d (eq_zero hx i)

end EBlocks
