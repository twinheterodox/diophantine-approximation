module
public import EBlocks.RowsAt
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {R : Type} [Fintype R] {ξ H : ℝ} {s P b r W j k h N B d L : ℕ}
  {S : Finset ℕ} {w : ℕ → ℕ} {p : ℝ[X]}

theorem word_supply (μ : R → Indices ξ b r W j k S w)
    (hb : 2 ≤ b) (ht : Tiles P h S w) (hw : P ≤ r*W) (hm : S.card ≤ W)
    (hn : 100 ≤ N) (hw' : W ≤ N)
    (hi : (d+1)*Fintype.card (Indices ξ b r W j k S w) ≤ N)
    (hB : Fintype.card (Indices ξ b r W j k S w)*W+(W+1) ≤ B) (hc : (s+1)*L*B^s ≤ N)
    (hp : IntegralData p s d L) (hne : p ≠ 0) (hz : p.IsRoot (Int.fract ξ))
    (hr : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → Transcendental ℚ z)
    (hj : s ≤ j) (hk : s ≤ k)
    (he : shift b r ^ W ≤ exp (-(P*log (b:ℝ))))
    (l : ℕ) (hh : 1 ≤ H)
    (hd : (l:ℝ)*(P*log (b:ℝ))/W ≤ P*log (b:ℝ))
    (hpl : relations (wordEntry ξ b r W j k S w) (P*log (b:ℝ)) H =
      relations (wordEntry ξ b r W j k S w) (P*log (b:ℝ)) ((N:ℝ)^64*H))
    (hcap : let a := coordinate (wordEntry ξ b r W j k S w) (P*log (b:ℝ)) H
            749 * finrank ℚ (level a l) ≤ 1000 * finrank ℚ (space a (capped _ _ W j k l s))) :
    let v := wordEntry ξ b r W j k S w
    let T := P*log (b:ℝ)
    (Fintype.card R:ℝ) - 0.251 * profile v T H l ≤
      finrank ℝ (span ℝ (boundedRows v μ N H ((l:ℝ)*T/W))) := by
  let v := wordEntry ξ b r W j k S w
  let T := P*log (b:ℝ)
  let M := multiplier ξ b r W j k S w
  have ht' : |shift b r| ≤ 1 := by rw [abs_of_nonneg (shift_unit hb _).1]; exact (shift_unit hb _).2
  have he' : |shift b r|^W ≤ exp (-T) := by rw [abs_of_nonneg (shift_unit hb _).1]; exact he
  obtain ⟨hy,hx⟩ := entry_bounds (ξ := ξ) (r := r) (S := S) (w := w) hb
  have hu (u : Indices ξ b r W j k S w) (hu : l ≤ u.1.val) :
      |v u| ≤ exp (-((l:ℝ)*T/W)) := by
    have hW : 0 < W := u.1.pos
    refine (mono_bound _ _ _ u hy hx).trans ((pow_le_pow_of_le_one (abs_nonneg _) ht' hu).trans ?_)
    apply le_of_pow_le_pow_left₀ hW.ne' (exp_pos _).le
    rw [← pow_mul,mul_comm l,pow_mul,← exp_nat_mul]
    apply (pow_le_pow_left₀ (by positivity) he' l).trans
    rw [← exp_nat_mul]
    apply le_of_eq
    congr 1
    field_simp
  have hma (i u) : |(M i u:ℝ)| ≤ W :=
    (counts_bound S (tile u) i).trans (by exact_mod_cast hm)
  have hθ : |Int.fract ξ| ≤ 1 := by rw [abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
  have hg := general_supply μ hn hw' hi hB hc hp hne hz hr hh hd hpl
    (layer _ _ W j k s) (upper _ _ W j k l) layer_last layer_mono hu hma hθ
    (by
      intro n _ u hu i h0
      obtain ⟨_,h1,h2⟩ := tile_move u i h0
      exact ⟨by have := hu.1; omega,by have := hu.2; omega⟩)
    (fun u h i h0 => Nat.le_trans h (tile_move u i h0).1)
    (fun n hn u hu => tile_error hb ht hw hm u (by have := hu.1; omega) (by have := hu.2; omega))
  obtain ⟨h1,h2⟩ := layer_rank v T H hj hk l
  dsimp only at hg hcap ⊢
  rw [h1,h2] at hg
  let a := coordinate v T H
  let V := span ℝ (boundedRows v μ N H ((l:ℝ)*T/W))
  have hnum : 1000 * Fintype.card R ≤ 1000 * finrank ℝ V + 251 * finrank ℚ (level a l) := by
    change Fintype.card R + _ ≤ finrank ℝ V + finrank ℚ (level a l) at hg
    change 749 * finrank ℚ (level a l) ≤ 1000 * finrank ℚ (space a _) at hcap
    linarith only [hg,hcap]
  have hreal : 1000 * (Fintype.card R:ℝ) ≤ 1000 * (finrank ℝ V:ℝ) + 251 * profile v T H l := by
    unfold profile; exact_mod_cast hnum
  change (Fintype.card R:ℝ) - 0.251 * profile v T H l ≤ finrank ℝ V
  linarith

end EBlocks
