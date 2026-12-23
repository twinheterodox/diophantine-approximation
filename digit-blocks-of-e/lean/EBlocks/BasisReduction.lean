module
public import EBlocks.DetBasis
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] {m : ℕ} {B T : ℝ}
  {G : Matrix ι ι ℤ} {a : ι → ℕ} {β : ι → ℝ}

theorem basis_reduction (hp : PadeData G a β B T)
    (hc : Fintype.card ρ = finrank ℚ (splitHull a (smallKernel G a β m B)))
    (hb : ∀ H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ),
      Function.Bijective (H.comp (splitHull a (smallKernel G a β m B)).subtype) →
      BasisBound a (smallKernel G a β m B) H) : Multiplicity G a β m B := by
  let U := Fintype.card ι
  let M := orderAt U m
  let V := smallKernel G a β m B
  let S := splitHull a V
  obtain ⟨_,_,_,hg,_,_,hw,_⟩ := hp
  obtain ⟨u,hu,hr⟩ := tier_select G hg hw _ hc
  let H := selectMap G u
  obtain ⟨x,d,hx,hd,hn,hdeg⟩ := hb H hu
  obtain ⟨A,hA⟩ := induced a hu
  let J := fun j n => polyCol H ((stepQ M a ^ n) (x j))
  have hJ : ∀ j n, J j (n+1) = (fun i => derivative (J j n i)) + A.map C *ᵥ J j n := by
    intro j n
    unfold J
    rw [pow_succ',mul_apply_eq_comp]
    exact polyCol_step H a hA (powers_in (hx j) _)
  have htr : (A.map C).trace = C A.trace := by simp [Matrix.trace]
  let h := fun i => vanishing U m (β (u i))
  obtain ⟨k,b,hk,hb',he⟩ := two_point_bound _ hJ htr h d
    (fun i j n hni => vanishes_at_zero (hx j) u i n hni) hn
  have hs : ∑ i, d i ≤ U^2 := by
    have hl : Fintype.card ρ ≤ U := by
      rw [hc]
      exact (Submodule.finrank_le _).trans_eq (finrank_pi ℚ)
    apply (sum_le_sum (s := univ) (g := fun _ => U) fun i _ => (hd i).le).trans
    rw [sum_const,card_univ,smul_eq_mul,pow_two]
    exact Nat.mul_le_mul_right _ hl
  have hk' : (k:ℤ) ≤ (m:ℤ)*gain G β S - finrank ℚ V + 2*(U:ℤ)^2 := by
    have hr' := rows_cost m G β hc hr
    rw [← Nat.cast_sum] at hr'
    change (↑(∑ i, h i) : ℤ) + ↑m * gain G β S = ↑M * ↑(Fintype.card ρ) at hr'
    change (wronskian J d).natDegree + finrank ℚ V ≤ M * Fintype.card ρ at hdeg
    zify at hdeg hs hk
    rw [Nat.cast_sum] at hr'
    linarith [sq_nonneg (U:ℤ)]
  refine ⟨(Int.natCast_nonneg _).trans hk',?_⟩
  unfold J at he
  rw [wronskian_at_one] at he
  apply covers hu _ (fun j => at_in (powers_in (hx j) _) _) _ he
  intro j
  exact at_one_mem (hx j) _ ((Int.ofNat_le.mpr (hb' j)).trans (by
    rw [Nat.cast_add]; exact add_le_add (Int.ofNat_le.mpr (hd j).le) hk'))

end EBlocks
