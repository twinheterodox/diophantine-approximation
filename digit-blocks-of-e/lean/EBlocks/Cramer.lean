module
public import EBlocks.Pivot
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Matrix Module Submodule Real
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem cramer_coordinates (A : Matrix κ κ ℤ) (b : κ → ℤ) (x : κ → ℚ)
    (h : A.map (Int.castRingHom ℚ) *ᵥ x = fun j => (b j:ℚ)) (i : κ) :
    ((A.updateCol i b).det:ℚ) = (A.det:ℚ) * x i := by
  let M := A.map (Int.castRingHom ℚ)
  have hu : (A.updateCol i b).map (Int.castRingHom ℚ) =
      M.updateCol i (fun j => (b j:ℚ)) := by
    ext j k
    by_cases hj : k = i <;> simp [M,hj]
  change (Int.castRingHom ℚ) _ = (Int.castRingHom ℚ) _ * _
  rw [RingHom.map_det,RingHom.map_det]
  change ((A.updateCol i b).map (Int.castRingHom ℚ)).det = M.det * x i
  rw [hu,← Matrix.cramer_apply,← h]
  change M.cramer (M *ᵥ x) i = M.det * x i
  rw [cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  rfl

/-- Solve a consistent integer system on independent columns using a
single pivot minor. The same denominator works in all coordinates. -/
theorem bounded_representation {N : ℕ} {H : ℝ} (hn : 100 ≤ N) (hh : 1 ≤ H)
    (hn' : Fintype.card ι ≤ N) (a : κ → ι → ℤ) (b : ι → ℤ)
    (ha : ∀ i j, |(a i j : ℝ)| ≤ exp H) (hb : ∀ j, |(b j : ℝ)| ≤ exp H)
    (hi : LinearIndependent ℚ (fun i j => (a i j : ℚ)))
    (hm : (fun j => (b j:ℚ)) ∈ span ℚ (Set.range (fun i j => (a i j : ℚ)))) :
    ∃ (d : ℤ) (c : κ → ℤ), d ≠ 0 ∧ |(d:ℝ)| ≤ exp ((N:ℝ)^2 * H) ∧
      (∀ i, |(c i:ℝ)| ≤ exp ((N:ℝ)^2 * H)) ∧ ∀ j, ∑ i, c i * a i j = d * b j := by
  have hk : Fintype.card κ ≤ N := by
    have ht := hi.fintype_card_le_finrank
    rw [finrank_pi] at ht
    exact ht.trans hn'
  obtain ⟨r,hr⟩ := pivot_rows _ hi
  obtain ⟨x,hx⟩ := (mem_span_range_iff_exists_fun ℚ).mp hm
  have hx' (j : ι) : ∑ i, x i * (a i j:ℚ) = (b j:ℚ) := by
    simpa [Finset.sum_apply] using congrFun hx j
  let A : Matrix κ κ ℤ := Matrix.of fun i j => a j (r i)
  let B := fun i => A.updateCol i (b ∘ r)
  have he : A.map (Int.castRingHom ℚ) *ᵥ x = fun j => (b (r j):ℚ) := by
    ext j
    simpa [Matrix.mulVec,dotProduct,A,mul_comm] using hx' (r j)
  have hc (i : κ) : ((B i).det:ℚ) = (A.det:ℚ) * x i :=
    cramer_coordinates A (b ∘ r) x he i
  have hd : A.det ≠ 0 := by
    intro hz
    apply hr
    change ((Int.castRingHom ℚ).mapMatrix A).det = 0
    rw [← RingHom.map_det,hz,map_zero]
  refine ⟨A.det,fun i => (B i).det,hd,minor_bound hn hh hk A (fun i j => ha j (r i)),?_,?_⟩
  · intro i
    apply minor_bound hn hh hk
    intro j k
    by_cases heq : k = i
    · simpa [B,Matrix.updateCol_apply,heq] using hb (r j)
    · simpa [B,Matrix.updateCol_apply,heq,A] using ha k (r j)
  · intro j
    have heq : ∑ i, ((B i).det:ℚ) * (a i j:ℚ) = (A.det:ℚ) * (b j:ℚ) := by
      simp_rw [hc,mul_assoc]
      rw [← Finset.mul_sum,hx']
    exact_mod_cast heq

end EBlocks
