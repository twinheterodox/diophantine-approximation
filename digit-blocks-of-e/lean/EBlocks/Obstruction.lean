module
public import EBlocks.LowBasis
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical

/-- A single column contradicting the conclusion of the arithmetic estimate.
The parameters and the column all belong to the same matrix. -/
def BadBox : Prop :=
  ∃ (m N : ℕ) (B₀ T : ℝ) (F : Matrix (Fin m) (Fin m) ℤ[X]) (b : Fin m → ℝ) (z : Fin m → ℤ),
    let U := 513*(N:ℝ)*m
    1 ≤ m ∧ 1 ≤ N ∧ 1 ≤ B₀ ∧ F.det ≠ 0 ∧
    (∀ i l, CoeffBound (F i l) N (exp B₀)) ∧
    (∀ i, -395/1024 ≤ b i ∧ b i ≤ 629/1024 ∧ ∃ d : ℤ, b i = (d:ℝ)/1024) ∧
    (∑ i, b i) ≤ -(m:ℝ)/128 ∧ B₀*exp (U^16) ≤ T ∧
    (∀ i, |(z i:ℝ)| ≤ exp (629*T/1024)) ∧
    (∀ i, |∑ l, atE (F i l)*(z l:ℝ)| ≤ exp (b i*T)) ∧
    ∀ c : Fin m → ℤ, (∀ i, |(c i:ℝ)| ≤ exp (U^20*B₀)) → (∑ i, c i*z i) = 0 → c = 0

variable {ι : Type} [Fintype ι] {m N W i : ℕ} {T G : ℝ}

theorem box_obstruction (v : ι → ℝ) (μ : Fin m ↪ ι)
    (hn : 10000 ≤ N) (hw : 0 < W) (hi : i ≤ N) (ht : exp ((N:ℝ)^49) ≤ T)
    (hm : 1 ≤ m) (hm' : m ≤ N)
    (hg : 0 < G) (hg' : log G < 0.611*T)
    (hv : ∀ i, (∃ z : ℤ, v (μ i) * G = z) ∧ |v (μ i)| ≤ 1)
    (hp : relations v T (heightAt N 64 i) = relations v T ((N:ℝ)^64*heightAt N 64 i))
    (hind : LinearIndependent ℚ (fun l => coordinate v T (heightAt N 64 i) (μ l)))
    {F : Matrix (Fin m) (Fin m) ℤ[X]} {s : Fin m → ℕ}
    (hf : RowData (v ∘ μ) N W (heightAt N 64 i) T F s) : BadBox := by
  let H := heightAt N 64 i
  obtain ⟨hd,hbound,hs,hmean,herr⟩ := hf
  rw [Subsingleton.elim (show DecidableEq (Fin m) from fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq (Fin m))] at hd
  obtain ⟨hh,hbig,_⟩ := height_budget hn hi ht
  obtain ⟨hsize,hnext⟩ := arithmetic_budget hn hi ht hm'
  choose z hz using fun l => (hv l).1
  have ht' : 0 ≤ T := (exp_pos _).le.trans ht
  have hN : (10000:ℝ) ≤ N := by exact_mod_cast hn
  have hB : 1 ≤ (N:ℝ)^2*H := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hh
  refine ⟨m,N,(N:ℝ)^2*H,T,F,β W ∘ s,z,hm,by omega,hB,hd,hbound,?_,?_,hsize,?_,?_,?_⟩
  · intro j
    have h := rounding hw (hs j)
    refine ⟨h.1,h.2.1,629 - (⌊(1024:ℝ)*s j/W⌋₊:ℤ),?_⟩
    simp [β]
  · simpa using hmean
  · intro j
    rw [← hz,abs_mul,abs_of_pos hg]
    apply (mul_le_of_le_one_left hg.le (hv j).2).trans
    rw [← log_le_iff_le_exp hg]
    linarith
  · intro j
    have he : ∑ l, atE (F j l)*(z l:ℝ) = G * ∑ l, atE (F j l)*(v ∘ μ) l := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro l _
      rw [← hz,Function.comp_apply]
      ring
    rw [he]
    exact box_error hw (hs j) hg hg'.le ht' (by rw [← mul_assoc]; exact hbig)
      (by rw [← mul_assoc]; exact herr j)
  · intro c hc he
    apply independent_no_small v T H _ μ hp hind c
    · exact fun l => (hc l).trans (exp_le_exp.mpr hnext)
    · apply (mul_eq_zero.mp (show (∑ l, (c l:ℝ)*v (μ l))*G = 0 from ?_)).resolve_right hg.ne'
      rw [Finset.sum_mul]
      simp_rw [mul_assoc,hz]
      exact_mod_cast he

end EBlocks
