module
public import EBlocks.WordSupply
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ξ : ℝ} {s P b r W j k h N B d L q : ℕ}
  {S : Finset ℕ} {w : ℕ → ℕ} {p : ℝ[X]}

theorem word_box (hb : 2 ≤ b) (ht : Tiles P h S w) (hw : P ≤ r*W) (hm : S.card ≤ W)
    (hn : 10000 ≤ N) (hw' : W ≤ N)
    (hi : (d+1)*Fintype.card (Indices ξ b r W j k S w) ≤ N)
    (hB : Fintype.card (Indices ξ b r W j k S w)*W+(W+1) ≤ B) (hc : (s+1)*L*B^s ≤ N)
    (hp : IntegralData p s d L) (hne : p ≠ 0) (hz : p.IsRoot (Int.fract ξ))
    (hr : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → Transcendental ℚ z)
    (hs : 0 < s) (hx' : 0 < Fintype.card (residues r S)) (hy' : 0 < Fintype.card (tokens ξ b S w))
    (hj : j = 4*s*Fintype.card (tokens ξ b S w)) (hk : k = 1000*s*Fintype.card (residues r S))
    (ha : 0 < r) (hl : 10000 ≤ W) (hq : 3*q = W)
    (he : shift b r ^ W ≤ exp (-(P*log (b:ℝ))))
    (hg : log ((b:ℝ)^(h*j+r*(k+q))) < 0.611*(P*log (b:ℝ)))
    (hT : exp ((N:ℝ)^49) ≤ P*log (b:ℝ)) : False := by
  let v := wordEntry ξ b r W j k S w
  let T := P*log (b:ℝ)
  have hi' : Fintype.card (Indices ξ b r W j k S w) ≤ N :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos d)).trans hi
  have hn' : dimension W (Fintype.card (tokens ξ b S w)) (Fintype.card (residues r S)) j k ≤ N :=
    (labels_card _ _ _ _ _).symm.le.trans hi'
  obtain ⟨i,hi'',hpl⟩ := padded_plateau v T N 64 hi' (by omega)
  let H := heightAt N 64 i
  obtain ⟨hh,hc',_⟩ := height_budget hn hi'' hT
  have hn0 : 100 ≤ N := by omega
  have hs' : 2*(N:ℝ)^2*H < T := by
    have ht' : 0 < (N:ℝ)^2*H := by positivity
    change 1000*(N:ℝ)^2*H ≤ T at hc'
    linarith
  have ht' : |shift b r| ≤ 1 := by rw [abs_of_nonneg (shift_unit hb _).1]; exact (shift_unit hb _).2
  have he' : |shift b r|^W ≤ exp (-T) := by rw [abs_of_nonneg (shift_unit hb _).1]; exact he
  obtain ⟨hy,hx⟩ := entry_bounds (ξ := ξ) (r := r) (S := S) (w := w) hb
  obtain ⟨hz',hpos,hdec,_⟩ := shift_profile ht' he' hy hx hn0 hh hn' hs' hq hl hpl
  obtain ⟨m,hm',μ,hμ,hμ',hind⟩ := low_basis v T H q
  have hmpos : 1 ≤ m := by
    have : 0 < profile v T H q := hpos
    rw [hμ] at this
    exact_mod_cast this
  have hμ'' : profile v T H q = (Fintype.card (Fin m):ℝ) := by rw [Fintype.card_fin,hμ]
  have hj' : s ≤ j := by rw [hj]; nlinarith
  have hk' : s ≤ k := by rw [hk]; nlinarith
  have hc'' := many_caps hs hy hx hn0 hh hn' hy' hx' hj hk hpl
  obtain ⟨F,f,hf⟩ := rows_at (v := v) μ ((exp_pos _).le.trans hT) hq hl hdec hz' hμ''
    (fun l _ hd => word_supply μ hb ht hw hm hn0 hw' hi hB hc hp hne hz hr hj' hk' he l hh hd hpl
      (hc'' l))
  exact no_bad_box (box_obstruction v μ hn (by omega) hi'' hT hmpos (hm'.trans hi')
    (pow_pos (by exact_mod_cast (show 0 < b by omega)) _) hg
    (fun l => entry_den hb ha ht _ (hμ' l)) hpl hind hf)

end EBlocks
