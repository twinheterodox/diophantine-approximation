module
public import EBlocks.Cramer
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module Submodule Real
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem combination_bound {N : ℕ} {H T : ℝ} (hn : 100 ≤ N) (hh : 1 ≤ H)
    (hk : Fintype.card κ ≤ N) (c : κ → ℤ) (x : κ → ℝ)
    (hc : ∀ i, |(c i:ℝ)| ≤ exp ((N:ℝ)^2*H)) (hx : ∀ i, |x i| ≤ exp (H-T)) :
    |∑ i, (c i:ℝ)*x i| ≤ exp (2*(N:ℝ)^2*H-T) := by
  have hnr : (100:ℝ) ≤ N := by exact_mod_cast hn
  have hm : (Fintype.card κ:ℝ) ≤ exp N := by
    have ht : (Fintype.card κ:ℝ) ≤ N := by exact_mod_cast hk
    linarith [add_one_le_exp (N:ℝ)]
  apply (abs_sum_le_sum_abs _ _).trans
  have hs (i : κ) (_ : i ∈ univ) : |(c i:ℝ)*x i| ≤ exp ((N:ℝ)^2*H)*exp (H-T) := by
    rw [abs_mul]
    exact mul_le_mul (hc i) (hx i) (abs_nonneg _) (exp_pos _).le
  apply (sum_le_sum hs).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hm (by positivity)).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  have h₁ : (N:ℝ) + 1 ≤ (N:ℝ)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ H by linarith)]

theorem small_in_span {N : ℕ} {H T : ℝ} (hn : 100 ≤ N) (hh : 1 ≤ H)
    (hn' : Fintype.card ι ≤ N) (v : ι → ℝ) (b : ι → ℤ)
    (hb : ∀ i, |(b i : ℝ)| ≤ exp H) (hm : (fun i => (b i : ℚ)) ∈ relations v T H) :
    |∑ i, (b i:ℝ)*v i| ≤ exp (2*(N:ℝ)^2*H-T) := by
  let G := {c : ι → ℤ | SmallVector v T H c}
  let a : G → ι → ℚ := fun c i => (c.val i:ℚ)
  obtain ⟨s,hi,hs⟩ := basis_indices a
  let : Finite s := hi.finite_of_isNoetherian
  let : Fintype s := Fintype.ofFinite s
  have hk := hi.fintype_card_le_finrank
  rw [finrank_pi] at hk
  have hs' : (fun i => (b i:ℚ)) ∈ span ℚ (Set.range fun j : s => a j) := by
    rw [hs]
    unfold relations at hm
    rw [Set.image_eq_range] at hm
    exact hm
  obtain ⟨d,c,hd,_,hc,he⟩ := bounded_representation hn hh hn'
    (fun j : s => j.val.val) b (fun j => j.val.property.1) hb hi hs'
  have hsum : (d:ℝ) * (∑ i, (b i:ℝ)*v i) =
      ∑ j : s, (c j:ℝ) * (∑ i, (j.val.val i:ℝ)*v i) := by
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul]
    congr 1
    exact_mod_cast (he i).symm
  have hd' : (1:ℝ) ≤ |(d:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |d| from Int.add_one_le_of_lt (abs_pos.mpr hd))
  apply (le_mul_of_one_le_left (abs_nonneg _) hd').trans
  rw [← abs_mul,hsum]
  exact combination_bound hn hh (hk.trans hn') c _ hc (fun j => j.val.property.2)

theorem one_survives {N : ℕ} {H T : ℝ} (hn : 100 ≤ N) (hh : 1 ≤ H)
    (hn' : Fintype.card ι ≤ N) (ht : 2*(N:ℝ)^2*H < T)
    (v : ι → ℝ) (o : ι) (ho : v o = 1) :
    (relations v T H).mkQ (Pi.single o 1) ≠ 0 := by
  intro he
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
  have h₁ := Real.one_le_exp (show 0 ≤ H by linarith)
  have h := small_in_span (T := T) hn hh hn' v (Pi.single o 1)
    (by intro i; by_cases h : i = o <;> simp [h,h₁,(exp_pos _).le])
    (by convert he using 1; ext i; simp [Pi.single_apply])
  simp [Pi.single_apply,ite_mul,ho] at h
  exact (not_le.mpr ht) h

end EBlocks
