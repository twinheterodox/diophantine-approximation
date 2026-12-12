module

public import SmoothConvergents.Thin

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset


theorem Signed.quotient {q n m : ℕ} (h : Signed q n 1) (hh : Signed q (m*n) 1) :
    Signed q m 1 := by
  unfold Signed at *
  push_cast at *
  rcases h with h|h <;> rw [h] at hh
  · simpa using hh
  simpa [neg_eq_iff_eq_neg,or_comm] using hh

theorem collide (p r v z a b : ℕ) (hp : p.Prime) (hr : r.Prime) (hn : p ≠ r)
    (h : Signed (p^v) (r^a*z) 1) (k : Signed (p^v) (r^b*z) 1)
    (hl : r^a*z < r^b*z) :
    rate p r*(p:ℝ)^v ≤ log (r^b*z:ℕ) := by
  have hz : 0 < z := by by_contra! hu;rw [show z=0 by omega] at hl;simp at hl
  have hab : a < b := by
    by_contra! he
    exact hl.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr.pos he))
  have h₁ : r^b*z = r^(b-a)*(r^a*z) := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hab.le]
  rw [h₁] at k ⊢
  have h₂ := linear_price p r hp hr hn v (b-a) (by omega) (h.quotient k)
  have hr' := hr.pos
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow]
  have h₃ : 0 ≤ log (r^a*z:ℕ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ r^a*z from Nat.mul_pos (pow_pos hr.pos _) hz))
  linarith [mul_nonneg (rate_pos hp hr).le (pow_nonneg (Nat.cast_nonneg (α:=ℝ) p) v)]

def lines (F : Finset ℕ) (D : ℕ) := F.card * (cap F D + 1)

def loss (p : ℕ) (F : Finset ℕ) (D : ℕ) := (2*p)^lines F D

/-- Fixed threshold D. Use a coarse bound for the number of axis lines,
since D may be increased before the starting level is chosen. -/
theorem rich_block (p : ℕ) (F : Finset ℕ) (N : ℕ → ℕ) (hp : SystemOfPrimes p F)
    (hm : Minima p F N) (D v : ℕ) (hv : 1 ≤ v)
    (hb : ∀ r ∈ F, (loss p F D:ℝ)*log (N v) < rate p r*(p:ℝ)^v) :
    ∃ w ≥ v, Rich F (N w) D ∧ N w ≤ N v^loss p F D := by
  obtain ⟨f,hf,hs⟩ := hm.sequence hp.1 hv
  have h (i : Fin (lines F D + 1)) : N (f i) ≤ N v^loss p F D :=
    (hs i).2.trans (Nat.pow_le_pow_right (hm v).1.1.le (Nat.pow_le_pow_right
      (by have := hp.1.pos;omega) (Nat.le_of_lt_succ i.isLt)))
  have he (i : Fin (lines F D + 1)) : Eligible F (p^v) (N (f i)) :=
    ⟨(hm _).1.1,(hm _).1.2.1,(hm _).1.2.2.down (hs i).1⟩
  by_contra! hno
  have thin' (i : Fin (lines F D+1)) :
      ∃ x : F × Fin (cap F D+1), ∃ a : ℕ, N (f i) = x.1.val^a*x.2.val := by
    have hnot : ¬Rich F (N (f i)) D := fun hh ↦
      (hno (f i) (hs i).1 hh).not_ge (h i)
    obtain ⟨r,hr,z,hz,a,ha⟩ := thin hp.2.1 (fun u hu ↦ (hp.2.2 u hu).1.pos) (he i) hnot
    exact ⟨(⟨r,hr⟩,⟨z,by omega⟩),a,ha⟩
  choose L a ha using thin'
  obtain ⟨i,j,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt L
    (by simp [lines];exact (Nat.lt_succ_self _).trans_eq (Fintype.card_fin _).symm)
  have ht (i j : Fin (lines F D+1)) (hij : i < j) (heq : L i = L j) : False := by
    have hlt : N (f i) < N (f j) := hf hij
    have hl := (he i).2.2
    have hu := (he j).2.2
    have ht := log_le_log (show (0:ℝ) < N (f j) by exact_mod_cast (by have := (he j).1;omega : 0 < N (f j)))
      (Nat.cast_le.mpr (h j))
    rw [Nat.cast_pow,log_pow] at ht
    rw [ha i,heq] at hl hlt
    rw [ha j] at hu hlt ht
    obtain ⟨hr,hn⟩ := hp.2.2 _ (L j).1.property
    exact (hb _ (L j).1.property).not_ge
      ((collide p _ v _ _ _ hp.1 hr hn hl hu hlt).trans ht)
  exact (lt_or_gt_of_ne hne).elim (fun hh ↦ ht i j hh heq) (fun hh ↦ ht j i hh heq.symm)

end SmoothConvergents
