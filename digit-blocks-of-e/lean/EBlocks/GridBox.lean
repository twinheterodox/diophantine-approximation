module
public import EBlocks.Obstruction
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module Real
open scoped Classical

variable {W B j k b r h P : ℕ} {S : Finset ℕ} {w : ℕ → ℕ} {T : ℝ}

theorem digit_obstruction (hb : 2 ≤ b) (hr : 0 < r) (ht : Tiles P h S w)
    (hm : S.card ≤ W) (he : shift b r ^ W ≤ exp (-T))
    (he' : ∀ u : ℕ, ∀ z : ℝ, |z| ≤ 1 →
      |(exp 1-2)*(shift b r ^ u*z) - trunc b r W u (digit b (exp 1)) S w z| ≤
        (S.card+1:ℝ)*exp (-T))
    (hg : log ((b:ℝ)^(h*j+r*(k+B))) < 0.611*T)
    (ha : Effective (digitEntry b r W j k S w) T B) : BadBox := by
  let α := ↥(pieces b S w)
  let γ := ↥(residues r S)
  let v := digitEntry b r W j k S w
  let N := dimension W (Fintype.card α) (Fintype.card γ) j k
  obtain ⟨hn,hw,hB,hT,i,hi,hh,_,hp,hz,hpos,hdec,_,hcap⟩ := ha
  let H := heightAt N 64 i
  have hW : 0 < W := by omega
  have hn' : Fintype.card (Labels α γ W j k) = N := labels_card _ _ _ _ _
  have hW' : W ≤ N := by
    exact (Nat.le_mul_of_pos_right W (Nat.choose_pos (Nat.le_add_left (Fintype.card α) j))).trans
      (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.le_add_left (Fintype.card γ) k)))
  have hT' : 0 ≤ T := (exp_pos _).le.trans hT
  obtain ⟨m,hm',μ,hμ,hμ',hind⟩ := low_basis v T H B
  have hmpos : 1 ≤ m := by
    have : 0 < profile v T H B := hpos
    rw [hμ] at this
    exact_mod_cast this
  have hnr : 100 ≤ N := le_trans (by decide) hn
  have hg' : 0 < (b:ℝ)^(h*j+r*(k+B)) :=
    pow_pos (by exact_mod_cast (show 0 < b by omega)) _
  obtain ⟨hy,hx⟩ := entry_unit (r := r) (S := S) (w := w) hb
  have ht' : |shift b r| ≤ 1 := by rw [abs_of_nonneg (shift_unit hb _).1]; exact (shift_unit hb _).2
  have he'' : |shift b r|^W ≤ exp (-T) := by rw [abs_of_nonneg (shift_unit hb _).1]; exact he
  have hμ'' : profile v T H B = (Fintype.card (Fin m):ℝ) := by rw [Fintype.card_fin,hμ]
  obtain ⟨F,s,hf⟩ := independent_rows μ hnr hh hn'.le hT' hB hw hdec hz hμ''
    (fun s _ u hu => high_entries hh ht' he'' hy hx s u hu)
    (fun s hs u hu => low_entries hb hh hW hT' (hm.trans hW') he' s hs u hu) hcap
  exact box_obstruction v μ hn hW hi hT hmpos (hm'.trans hn'.le) hg' hg
    (fun l => digit_den hb hr ht _ (hμ' l)) hp hind hf

theorem ready_obstruction {K n s : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ K) (hs : 1 ≤ s)
    (h : Ready b K n s S w) : BadBox := by
  have ha := ready_profile hb hk hs h
  obtain ⟨ht,hm,hr,_,_,he,he',hg,_⟩ := h
  exact digit_obstruction hb hr ht hm he he' hg ha

end EBlocks
