module
public import EBlocks.LargeSize
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {s d L b n C : ℕ} {ξ : ℝ} {p : ℝ[X]}

theorem integral_result (hp : IntegralData p s d L) (hne : p ≠ 0) (hz : p.IsRoot (Int.fract ξ))
    (hr : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → Transcendental ℚ z)
    (hs : 1 ≤ s) (hb : 2 ≤ b) (hc : 1 ≤ C) (hx : (threshold s d L:ℝ)*C ≤ log (log n)) :
    C*n < blocks (digit b ξ) (15*s*C*n) n := by
  by_contra! h
  let g := 800000*s
  let K := 15*s*C
  let W := K*mesh g
  let r := stepSize n g
  let u := 2^(sizeUnit s d L*C)
  have hk : 2 ≤ K := by unfold K; nlinarith [Nat.mul_le_mul hs hc]
  have hw : 10000 ≤ W := by
    have hg : 1 ≤ g := by unfold g; omega
    exact (show 10000 ≤ mesh g by unfold mesh; omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨hu,hn,hd,hl,hs',he⟩ := pad_size hc hx
  obtain ⟨S,w,ht,hd',hm,hp',hcost⟩ := relation_grid hc hs hn h
  let a := types (digit b ξ) S w
  let c := rests S r
  let j := 4*s*a
  let k := 1000*s*c
  have ha : a = Fintype.card (tokens ξ b S w) := by
    rw [Fintype.card_coe]; unfold a types tokens; congr! 2
  have hrest : c = Fintype.card (residues r S) := by rw [Fintype.card_coe]; rfl
  have hi : Fintype.card (Indices ξ b r W j k S w) = dimension W a c j k := by
    unfold Indices; rw [labels_card,← ha,← hrest]
  have hW : W ≤ dimension W a c j k := by
    exact (Nat.le_mul_of_pos_right W (Nat.choose_pos (Nat.le_add_left a j))).trans
      (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.le_add_left c k)))
  have hdim : dimension W a c j k ≤ u := grid_dimension hd' hp' d L
  obtain ⟨hn',hw',hi',hB,hc'⟩ := grid_padding hu hd hl hs' (hi.le.trans hdim) (hW.trans hdim)
  have hnpos : 0 < n := by exact_mod_cast ((exp_pos _).trans_le he : (0:ℝ) < n)
  obtain ⟨z,⟨hz',_⟩,_⟩ := ht.2 0 (by positivity)
  have ha' : 0 < Fintype.card (tokens ξ b S w) := by
    rw [Fintype.card_coe]
    exact card_pos.mpr ((show S.Nonempty from ⟨z,hz'⟩).image _)
  have hc'' : 0 < Fintype.card (residues r S) := by
    rw [Fintype.card_coe]
    exact card_pos.mpr ((show S.Nonempty from ⟨z,hz'⟩).image _)
  obtain ⟨hr',_,_,_,hw''⟩ := grid_bounds (show 1 ≤ g by unfold g; omega) hn K
  refine word_box (q := third K g) hb ht hw'' hm hn' hw' hi' hB hc' hp hne hz hr hs hc'' ha'
    (by unfold j; rw [ha]) (by unfold k; rw [hrest]) hr' hw ?_ (small_shift hb hw'') ?_
    (he.trans (time_lower hb hk n))
  · unfold third mesh; ring
  · have hh := log_den hb (hcost.trans_le (Nat.mul_le_mul_right _ (show 606 ≤ 611 by decide)))
    change log ((b:ℝ) ^ cost K n g j k) < 0.611*((K*n:ℕ)*log (b:ℝ))
    change log ((b:ℝ) ^ cost K n g j k) < _ at hh
    unfold K at hh ⊢; norm_num at hh ⊢
    linarith

end EBlocks
