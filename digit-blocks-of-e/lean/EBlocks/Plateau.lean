module
public import EBlocks.Imports
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Real Module
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def SmallVector (v : ι → ℝ) (T H : ℝ) (c : ι → ℤ) : Prop :=
  (∀ i, |(c i : ℝ)| ≤ exp H) ∧ |∑ i, (c i : ℝ)*v i| ≤ exp (H-T)

def relations (v : ι → ℝ) (T H : ℝ) : Submodule ℚ (ι → ℚ) :=
  Submodule.span ℚ ((fun c : ι → ℤ => fun i => (c i : ℚ)) '' {c | SmallVector v T H c})

def heightAt (N r i : ℕ) : ℝ := (N : ℝ)^(r*i)

theorem relations_mono (v : ι → ℝ) (T : ℝ) :
    Monotone (relations v T) := by
  intro H H' hh
  apply Submodule.span_mono
  apply Set.image_mono
  intro c hc
  exact ⟨fun i => (hc.1 i).trans (exp_le_exp.mpr hh),
    hc.2.trans (exp_le_exp.mpr (by linarith))⟩

theorem plateau (v : ι → ℝ) (T : ℝ) (N r : ℕ) (hN : Fintype.card ι = N) (hn : 1 ≤ N) :
    ∃ i ≤ N, relations v T (heightAt N r i) =
      relations v T ((N:ℝ)^r * heightAt N r i) := by
  let I := fun i => relations v T (heightAt N r i)
  have he (i : ℕ) : heightAt N r (i+1) = (N:ℝ)^r * heightAt N r i := by
    unfold heightAt
    rw [Nat.mul_add,Nat.mul_one,pow_add,mul_comm]
  by_contra! h
  have grow (i : ℕ) (hi : i ≤ N) : I i < I (i+1) := by
    refine lt_of_le_of_ne (relations_mono v T ?_) ?_
    · exact pow_le_pow_right₀ (by exact_mod_cast hn) (Nat.mul_le_mul_left r (by omega))
    · unfold I
      rw [he]
      exact h i hi
  have low (i : ℕ) (hi : i ≤ N+1) : i ≤ finrank ℚ (I i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (Submodule.finrank_lt_finrank_of_lt (grow i (by omega))))
  have top := (I (N+1)).finrank_le
  rw [finrank_pi,hN] at top
  have := low (N+1) le_rfl
  omega

def extendVector (μ : κ ↪ ι) (c : κ → ℤ) : ι → ℤ :=
  fun i => ∑ j, if μ j = i then c j else 0

omit [Fintype ι] in
theorem extension_bound (μ : κ ↪ ι) (c : κ → ℤ) {H : ℝ} (hc : ∀ j, |(c j:ℝ)| ≤ exp H)
    (i : ι) : |(extendVector μ c i:ℝ)| ≤ exp H := by
  by_cases hi : ∃ j, μ j = i
  · obtain ⟨j,rfl⟩ := hi
    simpa [extendVector,μ.injective.eq_iff] using hc j
  push Not at hi
  simp [extendVector,hi,(exp_pos H).le]

theorem extension_eval (μ : κ ↪ ι) (c : κ → ℤ) (v : ι → ℝ) :
    (∑ i, (extendVector μ c i:ℝ)*v i) = ∑ j, (c j:ℝ)*v (μ j) := by
  simp only [extendVector,Int.cast_sum,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem independent_no_small (v : ι → ℝ) (T H H' : ℝ) (μ : κ ↪ ι)
    (he : relations v T H = relations v T H')
    (hi : LinearIndependent ℚ (fun i => (relations v T H).mkQ (Pi.single (μ i) 1)))
    (c : κ → ℤ) (hc : ∀ i, |(c i:ℝ)| ≤ exp H')
    (hz : (∑ i, (c i:ℝ)*v (μ i)) = 0) : c = 0 := by
  have hmem : (fun i => (extendVector μ c i : ℚ)) ∈ relations v T H := by
    rw [he]
    apply Submodule.subset_span
    refine ⟨extendVector μ c,⟨extension_bound μ c hc,?_⟩,rfl⟩
    rw [extension_eval,hz,abs_zero]
    exact (exp_pos _).le
  have hsum : ∑ i, (c i:ℚ) • Pi.single (μ i) (1:ℚ) = (fun i => (extendVector μ c i : ℚ)) := by
    ext x
    simp [Pi.single_apply,extendVector,eq_comm]
  have hq : (∑ i, (c i:ℚ) • (relations v T H).mkQ (Pi.single (μ i) 1)) = 0 := by
    simp_rw [← map_smul]
    rw [← map_sum,hsum,Submodule.mkQ_apply]
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr hmem
  ext i
  have he' := Fintype.linearIndependent_iff.mp hi (fun i => (c i:ℚ)) hq i
  exact_mod_cast he'

end EBlocks
