module
public import EBlocks.WideAction
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι R : Type} [Fintype ι] [Fintype R] {N B d L W s : ℕ}
  {θ T H D : ℝ} {v : ι → ℝ} {p : ℝ[X]} {M : Matrix ι ι ℤ}

theorem axes_image {S U : Set ι} (h : ∀ j ∈ S, ∀ i, M i j ≠ 0 → i ∈ U) :
    (axes S).map (M.map (Int.castRingHom ℚ)).mulVecLin ≤ axes U := by
  rw [map_le_iff_le_comap]
  apply span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  rw [SetLike.mem_coe,mem_comap,mulVecLin_apply]
  have hx : M.map (Int.castRingHom ℚ) *ᵥ Pi.single j 1 =
      ∑ i, (M i j:ℚ) • (Pi.single i 1 : ι → ℚ) := by
    ext i; simp [Pi.single_apply,Finset.sum_apply,mulVec,dotProduct]
  rw [hx]
  apply Submodule.sum_mem
  intro i _
  by_cases h0 : M i j = 0
  · simp [h0]
  exact Submodule.smul_mem _ _ (subset_span ⟨i,h j hj i h0,rfl⟩)

theorem axes_useful (hb : Fintype.card ι*W+(W+1) ≤ B)
    (hm : ∀ i j, |(M i j:ℝ)| ≤ W) (hn : (s+1)*L*B^s ≤ N)
    {S : ℕ → Set ι} (ht : |θ| ≤ 1)
    (hmv : ∀ n < s, ∀ j ∈ S n, ∀ i, M i j ≠ 0 → i ∈ S (n+1))
    (he : ∀ n < s, ∀ j ∈ S n, |∑ i, (M i j:ℝ)*v i - θ*v j| ≤ (W+1:ℝ)*exp (-T))
    (hp : IntegralData p s d L) (hz : p.IsRoot θ) (hh : 1 ≤ H) (hd : D ≤ T)
    (x : ι → ℚ) (hx : x ∈ axes (S 0)) :
    aeval ((M.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ)) p *ᵥ extendVec ℝ x ∈
      useful v d N H D := by
  rw [show (M.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) = M.map (Int.castRingHom ℝ) by
    ext; simp]
  unfold axes at hx
  induction hx using span_induction with
  | mem _ h =>
    obtain ⟨j,hj,rfl⟩ := h
    convert matrix_useful hb hm hn hp hh hd j (matrix_approx hb hm hn ht hmv he hp hz j hj) using 1
    ext i; simp [mulVec,dotProduct,extendVec,Pi.single_apply,apply_ite Rat.cast]
  | zero => simp
  | add _ _ _ _ h g => rw [map_add,mulVec_add]; exact add_mem h g
  | smul _ _ _ h => rw [map_smul,mulVec_smul]; exact Submodule.smul_of_tower_mem _ _ h

theorem general_supply (μ : R → ι) (hn : 100 ≤ N) (hw : W ≤ N)
    (hi : (d+1)*Fintype.card ι ≤ N)
    (hb : Fintype.card ι*W+(W+1) ≤ B) (hc : (s+1)*L*B^s ≤ N)
    (hp : IntegralData p s d L) (hne : p ≠ 0) (hz : p.IsRoot θ)
    (hr : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → Transcendental ℚ z)
    (hh : 1 ≤ H) (hd : D ≤ T) (hpl : relations v T H = relations v T ((N:ℝ)^64*H))
    (S : ℕ → Set ι) (U : Set ι) (hs : S s = Set.univ) (hmono : Monotone S)
    (hu : ∀ i ∈ U, |v i| ≤ exp (-D))
    (hm : ∀ i j, |(M i j:ℝ)| ≤ W) (ht : |θ| ≤ 1)
    (hmv : ∀ n < s, ∀ j ∈ S n, ∀ i, M i j ≠ 0 → i ∈ S (n+1))
    (hu' : ∀ j ∈ U, ∀ i, M i j ≠ 0 → i ∈ U)
    (he : ∀ n < s, ∀ j ∈ S n, |∑ i, (M i j:ℝ)*v i - θ*v j| ≤ (W+1:ℝ)*exp (-T)) :
    let I := relations v T H
    Fintype.card R + finrank ℚ ((axes (S 0 \ U)).map I.mkQ) ≤
      finrank ℝ (span ℝ (boundedRows v μ N H D)) + finrank ℚ ((axes (S s \ U)).map I.mkQ) := by
  have hi' : Fintype.card ι ≤ N := (Nat.le_mul_of_pos_left _ (Nat.succ_pos d)).trans hi
  let A := M.map (Int.castRingHom ℚ)
  let I := relations v T H
  have ha (n) (h : n < s) := axes_image (hmv n h)
  have hd' (n) (h : n < s) : (discard I (S n) U).map A.mulVecLin ≤ discard I (S (n+1)) U := by
    rw [discard,Submodule.map_sup]
    apply sup_le_sup
    · apply le_inf ((map_mono inf_le_left).trans (ha n h))
      rintro _ ⟨x,hx,rfl⟩
      have hact : actsWide W M v θ T (S n)ᶜ :=
        ⟨ht,hm,fun j hj => he n h j (by simpa using hj)⟩
      exact wide_preserves hw hn hh hi' hpl hact hx.2 (fun i h => axes_zero hx.1 h)
    · exact axes_image fun j hj i h0 => ⟨hmv n h j hj.1 i h0,hu' j hj.2 i h0⟩
  have h1 := real_rank A S U I s hs hmono ha hd' p hne hp.1 hr (useful v d N H D)
    (useful_discard _ _ hh hd hu) (axes_useful hb hm hc ht hmv he hp hz hh hd)
  have h2 := wide_supply (D := D) v μ hn hh hi
  dsimp only
  unfold I at h1
  omega

end EBlocks
