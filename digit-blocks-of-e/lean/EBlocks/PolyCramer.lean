module
public import EBlocks.PolyMinor
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ℕ} {H : ℝ}

theorem cramer_eval (f : ℤ[X] →+* ℝ) (A : Matrix κ κ ℤ[X]) (b : κ → ℤ[X]) (x : κ → ℝ)
    (h : A.map f *ᵥ x = f ∘ b) (i : κ) :
    f (A.updateCol i b).det = f A.det * x i := by
  have hu : (A.updateCol i b).map f = (A.map f).updateCol i (f ∘ b) := by
    ext j k
    by_cases hj : k = i <;> simp [hj]
  rw [RingHom.map_det,RingHom.map_det]
  change ((A.updateCol i b).map f).det = (A.map f).det * x i
  rw [hu,← Matrix.cramer_apply,← h,cramer_eq_adjugate_mulVec,mulVec_mulVec,
    adjugate_mul,smul_mulVec,one_mulVec]
  rfl

theorem affine_coordinates (f : ℤ[X] →+* ℝ) (hn : 100 ≤ N) (hh : 1 ≤ H)
    (hn' : Fintype.card ι ≤ N) (a : κ → ι → ℤ[X]) (b : ι → ℤ[X])
    (ha : ∀ i j, AffineSize (a i j) (exp H+N+3)) (hb : ∀ j, AffineSize (b j) (exp H+N+3))
    (hi : LinearIndependent ℝ (fun i => f ∘ a i))
    (hm : f ∘ b ∈ span ℝ (Set.range (fun i => f ∘ a i))) :
    ∃ (d : ℤ[X]) (c : κ → ℤ[X]), f d ≠ 0 ∧ CoeffBound d N (exp ((N:ℝ)^2 * H)) ∧
      (∀ i, CoeffBound (c i) N (exp ((N:ℝ)^2 * H))) ∧
      ∑ i, f (c i) • (f ∘ a i) = f d • (f ∘ b) := by
  have hk : Fintype.card κ ≤ N := by
    have ht := hi.fintype_card_le_finrank
    rw [finrank_pi] at ht
    exact ht.trans hn'
  obtain ⟨r,hr⟩ := pivot_rows _ hi
  obtain ⟨x,hx⟩ := (mem_span_range_iff_exists_fun ℝ).mp hm
  let A : Matrix κ κ ℤ[X] := Matrix.of fun i j => a j (r i)
  let B := fun i => A.updateCol i (b ∘ r)
  have he : A.map f *ᵥ x = f ∘ (b ∘ r) := by
    ext j
    simpa [Matrix.mulVec,dotProduct,A,mul_comm,Finset.sum_apply] using congrFun hx (r j)
  have hc (i : κ) : f (B i).det = f A.det * x i := cramer_eval f A (b ∘ r) x he i
  have hd : f A.det ≠ 0 := by rw [RingHom.map_det]; exact hr
  refine ⟨A.det,fun i => (B i).det,hd,affine_minor hn hh hk A (fun i j => ha j (r i)),?_,?_⟩
  · intro i
    apply affine_minor hn hh hk
    intro j k
    by_cases heq : k = i
    · simpa [B,Matrix.updateCol_apply,heq] using hb (r j)
    · simpa [B,Matrix.updateCol_apply,heq,A] using ha k (r j)
  · simp_rw [hc,mul_smul]
    rw [← Finset.smul_sum,hx]

end EBlocks
