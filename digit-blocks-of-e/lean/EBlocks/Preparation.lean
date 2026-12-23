module
public import EBlocks.Products
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Real
open scoped Classical

def Ready (b K n s : ℕ) (S : Finset ℕ) (w : ℕ → ℕ) : Prop :=
  let a := stepSize n s
  let h := cellSize n s
  let W := K*mesh s
  let v := digit b (exp 1)
  let T := ((K*n : ℕ) : ℝ)*log b
  let d := types v S w
  let p := rests S a
  let N := dimension W d p (3*d) (1000*p)
  let G := (b : ℝ)^cost K n s (3*d) (1000*p)
  Tiles (K*n) h S w ∧ S.card ≤ W ∧ 0 < a ∧
    (∀ x ∈ S, x/a < W) ∧
    |exp 1 - 2 - products b a v S w| ≤ exp (-T) ∧
    shift b a ^ W ≤ exp (-T) ∧
    (∀ u : ℕ, ∀ z : ℝ, |z| ≤ 1 →
      |(exp 1-2)*(shift b a ^ u*z) - trunc b a W u v S w z| ≤ (S.card+1:ℝ)*exp (-T)) ∧
    log G < 0.611*T ∧ (n:ℝ) ≤ T ∧ exp ((N:ℝ)^49) ≤ n

variable {n K C s b : ℕ} {S : Finset ℕ} {w : ℕ → ℕ}

theorem ready_of_grid (hb : 2 ≤ b) (hk : 2 ≤ K) (hs : 1 ≤ s)
    (hn : 1000*mesh s ≤ n) (ht : Tiles (K*n) (cellSize n s) S w)
    (hm : S.card ≤ K*mesh s)
    (hc : 1000 * cost K n s (3*types (digit b (exp 1)) S w)
      (1000*rests S (stepSize n s)) < 611*(K*n))
    (he : exp ((dimension (K*mesh s) (types (digit b (exp 1)) S w)
      (rests S (stepSize n s)) (3*types (digit b (exp 1)) S w)
      (1000*rests S (stepSize n s)) : ℝ)^49) ≤ n) :
    Ready b K n s S w := by
  obtain ⟨ha,_,_,_,hW⟩ := grid_bounds hs hn K
  refine ⟨ht,hm,ha,fun _ => small_exponent ht ha hW,?_,small_shift hb hW,?_,?_,
    time_lower hb hk n,he⟩
  · rw [← fract_e]
    exact small_error hb _ ht _
  · intro u z hz
    rw [← fract_e]
    exact trunc_error hb ht hW _ u hz
  · have hh := log_den hb hc
    norm_num at hh ⊢
    linarith

/-- The complete numerical and digit preparation in the longer prefix case. -/
theorem prepare_first (hb : 2 ≤ b) (hk : 32 ≤ K) (hx : 3000*(K : ℝ) ≤ log (log n))
    (hq : 32 * blocks (digit b (exp 1)) (K*n) n ≤ K*n) :
    ∃ S w, Ready b K n 136 S w ∧
      32 * types (digit b (exp 1)) S w ≤ 400*K ∧ S.card ≤ 140*K ∧
      rests S (stepSize n 136) ≤ 4*K := by
  obtain ⟨S,w,ht,d,m,p,hc⟩ := first_grid hk hx hq
  have hl := long_prefix (n := n) (by
    have : (32 : ℝ) ≤ K := by exact_mod_cast hk
    linarith)
  exact ⟨S,w,ready_of_grid hb (by omega) (by decide) (le_trans (by decide) hl)
    ht (m.trans (by unfold mesh; omega)) (hc.trans_le (Nat.mul_le_mul_right _ (by decide)))
    (first_budget hk hx d p),d,m,p⟩

/-- The complete numerical and digit preparation in the shorter prefix case. -/
theorem prepare_second (hb : 2 ≤ b) (hc : 1 ≤ C) (hx : 100000000*(C : ℝ) ≤ log (log n))
    (hq : blocks (digit b (exp 1)) (11*C*n) n ≤ C*n) :
    ∃ S w, Ready b (11*C) n 800000 S w ∧
      types (digit b (exp 1)) S w ≤ 811900*C ∧ S.card ≤ 8805500*C ∧
      rests S (stepSize n 800000) ≤ 5500*C := by
  obtain ⟨S,w,ht,d,m,p,hcost⟩ := second_grid hc hx hq
  have hl := long_prefix (n := n) (by
    have : (1 : ℝ) ≤ C := by exact_mod_cast hc
    linarith)
  exact ⟨S,w,ready_of_grid hb (by omega) (by decide) hl ht
    (m.trans (by unfold mesh; omega)) hcost (second_budget hc hx d p),d,m,p⟩

end EBlocks
