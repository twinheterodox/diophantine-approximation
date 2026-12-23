module
public import EBlocks.DegreeCount
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ρ α : Type} [Fintype ρ] {M : ℕ}

theorem weight_count (d : ℕ) (hd : d ≤ M) :
    (∑ q : Fin M, if M-q.val ≤ M-d then 1 else 0) = M-d := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if M-i ≤ M-d then 1 else 0),sum_boole]
  have h : (Finset.range M).filter (fun i => M-i ≤ M-d) = Ico d M := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [h,Nat.card_Ico,Nat.cast_id]

theorem select_degree (v : α → ρ → Fr) (d : α → ℕ) (hd : ∀ i, d i ≤ M)
    (hv : span Fr (Set.range v) = ⊤) (b : Fin M → ℕ)
    (hb : ∀ q, b q ≤ finrank Fr (span Fr (v '' {i | M-q.val ≤ M-d i}))) :
    ∃ f : ρ → α, LinearIndependent Fr (fun j => v (f j)) ∧
      (∑ j, d (f j)) + ∑ q, b q ≤ M * Fintype.card ρ := by
  obtain ⟨f,hf,he⟩ := select_rows v (fun i => M-d i) M hv
  refine ⟨f,hf,?_⟩
  have h : ∑ q, b q ≤ ∑ i, (M-d (f i)) := by
    calc
      _ ≤ ∑ q : Fin M, ∑ i, if M-q.val ≤ M-d (f i) then 1 else 0 := by
        refine sum_le_sum fun q _ => (hb q).trans ?_
        rw [he _ (Nat.sub_le _ _),sum_boole,Nat.cast_id]
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => weight_count _ (hd _)
  apply (Nat.add_le_add_left h _).trans
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ : ρ, M := sum_congr rfl fun i _ => Nat.add_sub_of_le (hd _)
    _ ≤ _ := by rw [sum_const,card_univ,smul_eq_mul,mul_comm]

theorem det_degree (A : Matrix ρ ρ ℚ[X]) (d : ρ → ℕ) (hd : ∀ i j, (A i j).natDegree ≤ d j) :
    A.det.natDegree ≤ ∑ j, d j := by
  rw [det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  rw [← map_intCast (C : ℚ →+* ℚ[X])]
  exact (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans
    (sum_le_sum (fun j _ => hd (σ j) j)))

end EBlocks
