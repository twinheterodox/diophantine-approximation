module
public import EBlocks.GridBox
@[expose] public section
noncomputable section
namespace EBlocks
open Filter Real
open scoped Classical

variable {b n K C : ℕ}

theorem first_reduction (h : ¬ BadBox) (hb : 2 ≤ b) (hk : 32 ≤ K)
    (hx : 3000*(K:ℝ) ≤ log (log n)) :
    (K:ℝ)*n/32 < blocks (digit b (exp 1)) (K*n) n := by
  by_contra! he
  have hm : 32*blocks (digit b (exp 1)) (K*n) n ≤ K*n := by
    exact_mod_cast (show 32*(blocks (digit b (exp 1)) (K*n) n:ℝ) ≤ K*(n:ℝ) by linarith)
  obtain ⟨S,w,hr,_⟩ := prepare_first hb hk hx hm
  exact h (ready_obstruction hb (by omega) (by decide) hr)

theorem real_reduction (h : ¬ BadBox) (hb : 2 ≤ b) (c : ℝ) (hc : 1 ≤ c)
    (hK : (K:ℝ) = 32*c) (hx : 96000*c ≤ log (log n)) :
    c*n < blocks (digit b (exp 1)) (K*n) n := by
  have hk : 32 ≤ K := by exact_mod_cast (show (32:ℝ) ≤ K by linarith)
  rw [show c*n = (K:ℝ)*n/32 by rw [hK]; ring]
  exact first_reduction h hb hk (by linarith)

theorem second_reduction (h : ¬ BadBox) (hb : 2 ≤ b) (hc : 1 ≤ C)
    (hx : 100000000*(C:ℝ) ≤ log (log n)) :
    C*n < blocks (digit b (exp 1)) (11*C*n) n := by
  by_contra! he
  obtain ⟨S,w,hr,_⟩ := prepare_second hb hc hx he
  exact h (ready_obstruction hb (by omega) (by decide) hr)

theorem e_reduction (h : ¬ BadBox) (hb : 2 ≤ b) :
    (∀ n : ℕ, (n:ℝ)*log (log n)/100000 < complexity b (exp 1) n) ∧
    Tendsto (fun n : ℕ => (complexity b (exp 1) n:ℝ) / n) atTop atTop := by
  have ht (n : ℕ) := from_prefix (n := n) hb (fun _ => first_reduction h hb)
  exact ⟨ht,divergent_ratio (by norm_num : (0:ℝ) < 100000) (Eventually.of_forall ht)⟩

end EBlocks
