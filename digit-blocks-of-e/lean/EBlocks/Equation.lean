module
public import EBlocks.Admissible
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι κ R : Type} [Fintype ι] [Fintype κ] [Fintype R] {N : ℕ} {H D : ℝ}

def atE := (aeval (exp 1) : ℤ[X] →ₐ[ℤ] ℝ).toRingHom

def system (μ : R → ι) (c a : κ → ι → ℤ) : Matrix ι (R ⊕ κ) ℤ[X] :=
  .of fun i => Sum.elim (fun j => if i = μ j then 1 else 0)
    (fun j => C (-a j i) + C (c j i) * X)

def leftSide (μ : R → ι) : Matrix ι R ℝ :=
  .of fun i j => if i = μ j then 1 else 0

def rightSide (c a : κ → ι → ℤ) :=
  (rationalCols a).map (algebraMap ℚ ℝ) - exp 1 • (rationalCols c).map (algebraMap ℚ ℝ)

omit [Fintype ι] [Fintype κ] in
theorem right_apply (c a : κ → ι → ℤ) (i : ι) (j : κ) :
    rightSide c a i j = a j i - exp 1 * (c j i:ℝ) := by
  simp [rightSide,rationalCols]

omit [Fintype κ] [Fintype R] in
theorem system_size {v : ι → ℝ} (μ : R → ι) {c a : κ → ι → ℤ}
    (ha : ∀ j, Acceptable v N H D (c j) (a j)) (i : ι) (j : R ⊕ κ) :
    AffineSize (system μ c a i j) (exp H+N+3) := by
  cases j with
  | inl j =>
    by_cases he : i = μ j
    · refine ⟨1,0,by simp [system,he],?_,?_⟩ <;> norm_num <;>
        linarith [exp_pos H,Nat.cast_nonneg (α := ℝ) N]
    · refine ⟨0,0,by simp [system,he],?_,?_⟩ <;> norm_num <;> positivity
  | inr j =>
    exact ⟨-a j i,c j i,rfl,by simpa using (ha j).2.1 i,(ha j).1 i⟩

omit [Fintype ι] in
theorem system_eq (μ : R → ι) (c a : κ → ι → ℤ) (x : R ⊕ κ → ℝ) :
    (system μ c a).map atE *ᵥ x = 0 ↔
    leftSide μ *ᵥ (x ∘ Sum.inl) = rightSide c a *ᵥ (x ∘ Sum.inr) := by
  have hl (i : ι) (j : R) : atE (system μ c a i (.inl j)) = leftSide μ i j := by
    by_cases h : i = μ j <;> simp [system,leftSide,h]
  have hr (i : ι) (j : κ) : atE (system μ c a i (.inr j)) = -rightSide c a i j := by
    rw [right_apply]
    simp [system,atE]
    ring
  rw [← sub_eq_zero (a := leftSide μ *ᵥ _)]
  exact iff_of_eq (congrArg (· = 0) (by
    ext i
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.map_apply,hl,hr,
      neg_mul,sum_neg_distrib,Pi.sub_apply,Function.comp_apply,sub_eq_add_neg]))

theorem evaluate_system {v : ι → ℝ} (μ : R → ι) {c a : κ → ι → ℤ}
    (ha : ∀ j, Acceptable v N H D (c j) (a j)) (hn : 100 ≤ N) (hh : 1 ≤ H)
    (hk : Fintype.card κ ≤ N) {x : R ⊕ κ → ℝ}
    (hx : x ∈ solutions atE (system μ c a) N H) :
    x ∘ Sum.inl ∈ boundedRows v μ N H D := by
  obtain ⟨he,p,rfl,hp⟩ := hx
  have he' := (system_eq μ c a _).mp he
  refine ⟨?_,p ∘ Sum.inl,fun _ => rfl,fun j => hp _⟩
  let x := atE ∘ p
  have hL : ∑ j, (x ∘ Sum.inl) j * v (μ j) =
      ∑ i, (leftSide μ *ᵥ (x ∘ Sum.inl)) i * v i := by
    simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
    rw [Finset.sum_comm (s := (univ : Finset ι))]
    simp [leftSide]
  rw [hL,he']
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,right_apply]
  rw [Finset.sum_comm]
  have hR (i : ι) (j : κ) : ((a j i:ℝ) - exp 1*c j i) * (x ∘ Sum.inr) j * v i =
      (x ∘ Sum.inr) j * (((a j i:ℝ) - exp 1*c j i) * v i) := by ring
  unfold x at hR
  simp_rw [hR,← Finset.mul_sum]
  exact cost_sum hn hh hk (x ∘ Sum.inr) _ (fun j => eval_cost hn hh (hp (.inr j))) (fun j => (ha j).2.2)

end EBlocks
