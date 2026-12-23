module
public import EBlocks.ChooseBasis
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {m : ℕ} {B T : ℝ}
  {G : Matrix ι ι ℤ} {a : ι → ℕ} {β : ι → ℝ}
  {b n K C : ℕ}

theorem multiplicity (hp : PadeData G a β B T) : Multiplicity G a β m B := by
  apply basis_reduction hp (Fintype.card_fin _)
  exact fun _ hh => basis_bound (lt_of_lt_of_le (by decide : 0 < 513) hp.1) hh

theorem pade (hp : PadeData G a β B T) : PadeConclusion G a β B T := by
  exact from_multiplicity hp fun _ _ => multiplicity hp

theorem no_bad_box : ¬ BadBox := by
  intro h
  obtain ⟨_,_,_,_,_,_,_,hp,_,hn⟩ := multiplicity_reduction h
  exact hn (multiplicity hp)

/-- Theorem 1, including convergence along the entire sequence. -/
theorem theorem_one (hb : 2 ≤ b) :
    (∀ n : ℕ, (n:ℝ)*log (log n)/100000 < complexity b (exp 1) n) ∧
    Filter.Tendsto (fun n : ℕ => (complexity b (exp 1) n:ℝ) / n) Filter.atTop Filter.atTop := by
  exact e_reduction no_bad_box hb

/-- Theorem 2 for the first prefix, with an integral length multiplier. -/
theorem theorem_two_real (hb : 2 ≤ b) (c : ℝ) (hc : 1 ≤ c)
    (hK : (K:ℝ) = 32*c) (hx : 96000*c ≤ log (log n)) :
    c*n < blocks (digit b (exp 1)) (K*n) n := by
  exact real_reduction no_bad_box hb c hc hK hx

/-- Both integral prefix bounds of Theorem 2. -/
theorem theorem_two (hb : 2 ≤ b) (hc : 1 ≤ C) :
    (96000*(C:ℝ) ≤ log (log n) → C*n < blocks (digit b (exp 1)) (32*C*n) n) ∧
    (100000000*(C:ℝ) ≤ log (log n) → C*n < blocks (digit b (exp 1)) (11*C*n) n) := by
  refine ⟨fun h => ?_,second_reduction no_bad_box hb hc⟩
  exact_mod_cast theorem_two_real (n := n) (K := 32*C) hb C (by exact_mod_cast hc)
    (by push_cast; rfl) h

end EBlocks
