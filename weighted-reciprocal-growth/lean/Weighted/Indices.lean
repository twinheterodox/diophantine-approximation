module

public import Weighted.Criterion

@[expose] public section

namespace Weighted
open Filter Real

lemma large_terms {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) {c : ℝ} (hc : 1 < c)
    (hg : ∀ H : ℝ, ∃ᶠ i : ℕ in atTop, H < log (a i) / c^(i+1))
    (x : ℕ → ℕ) (hx : ∀ i, a i ≤ x i) (H : ℝ) :
    ∃ᶠ i : ℕ in atTop, H*c^i < log (x i) := by
  have hc0 : 0 < c := by linarith
  refine (hg (H/c)).mono fun i hi => ?_
  have h := (lt_div_iff₀ (by positivity : 0 < c^(i+1))).mp hi
  rw [pow_succ, show H/c*(c^i*c) = H*c^i by field_simp] at h
  exact h.trans_le (log_le_log (by exact_mod_cast ha i) (by exact_mod_cast hx i))

lemma index_le {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (hm : StrictMono a) (i : ℕ) :
    i+1 ≤ a i := by
  induction i with
  | zero => exact ha 0
  | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hm (Nat.lt_succ_self i)))

end Weighted
