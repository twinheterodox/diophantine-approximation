module
public import CurveDigits.Copies
@[expose] public section
noncomputable section
namespace CurveDigits.Frame
open Finset
open scoped Classical

private theorem saving {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (S : Finset ι) (D : ℕ) (hn : S.Nonempty) (hsize : Fintype.card ι ≤ D * S.card)
    (B : ℝ) (hb : 1 ≤ B) (cap : ∀ i, f i ≤ B)
    (gain : ∀ i ∈ S, f i * B^D < 1) : ∏ i, f i < 1 := by
  have bp : 0 < B := by linarith
  have a : (∏ i ∈ S, f i) * (B^D)^S.card < 1 := by
    rw [← prod_const, ← prod_mul_distrib]
    by_cases h : ∃ i ∈ S, f i = 0
    · obtain ⟨i,hi,he⟩ := h
      rw [prod_eq_zero hi (by simp [he])]
      norm_num
    push Not at h
    simpa using (prod_lt_prod_of_nonempty₀ (s := S) (f := fun i => f i * B^D)
      (g := fun _ => (1 : ℝ)) (fun i hi => mul_pos ((hf i).lt_of_ne (h i hi).symm)
        (by positivity)) gain hn)
  rw [← prod_mul_prod_compl S]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hf i)) a
  rw [← pow_mul]
  exact (prod_le_prod₀ (s := Sᶜ) (g := fun _ => B) (fun i _ => hf i) (fun i _ => cap i)).trans
    (by rw [prod_const]; exact pow_le_pow_right₀ hb ((card_le_univ _).trans hsize))

variable (w : Frame) {d : Type} [Fintype d]

/-- The cost of a pivot depends on q alone. In particular there is
no dependence on the size of the support of c in the final exponent. -/
theorem estimate {F : Periods} (st : w.Subspace F) (z : d → w.Ω)
    (hz : ∀ i, z i ∈ w.L ∧ w.integral (z i))
    (li : ∀ J : Finset w.G, LinearIndependent ℚ (w.point z J))
    (B : ℝ) (hb : 1 ≤ B) (bound : ∀ i, ‖z i‖ ≤ B * w.p (z i)) (floor : ∀ i, 1 ≤ w.p (z i) * B)
    (T : Finset w.G) (c : d → w.G → ℂ) (hc : ∀ i g, c i g ∈ F)
    (j : d) (q : w.G) (hq : q ∈ T) (top : ∀ g ∈ T, g ≤ q) (pivot : c j q ≠ 0) :
    ‖w.u q‖ ≤ B * B^(Fintype.card d * 2) * ‖w.form z T c‖ := by
  obtain ⟨H,J,hH,hJ,hshift⟩ := boxes T
  let ρ := w.form z T c
  let D := Fintype.card d * 2
  let P : H → d × J := fun a => (j, ⟨a.val+q,hshift _ a.property _ hq⟩)
  let S := univ.image P
  have hcard : S.card = H.card := by
    have hp : Function.Injective P := by
      intro a b he
      exact Subtype.ext (add_right_cancel (congrArg (fun i : d × J => i.2.val) he :
        a.val + q = b.val + q))
    simp [S, card_image_of_injective _ hp]
  have ss : Fintype.card (d × J) ≤ D * S.card := by
    rw [Fintype.card_prod, Fintype.card_coe, hcard, show D = _ from rfl, mul_assoc]
    exact Nat.mul_le_mul_left _ hJ
  let f (i : d × J) := ‖w.rows z J H j q ρ i‖ / w.p (w.point z J i)
  have bp : 0 < B := by linarith
  have pp (i : d × J) : 0 < w.p (w.point z J i) :=
    w.positive _ (w.L.mul_mem (hz i.1).1 (w.unit_mem _)) ((li J).ne_zero i)
  have lower : 1 ≤ ∏ i, f i := by
    unfold f
    rw [prod_div_distrib, one_le_div (prod_pos fun i _ => pp i)]
    exact w.copies st z hz li T J H c hc j q hq top pivot hshift
  by_contra! h
  have gain (i : d × J) (hi : i ∈ S) : f i * B^D < 1 := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    rw [show f (P a) = _ from rfl, div_mul_eq_mul_div, div_lt_one (pp _)]
    simp only [rows, P, add_sub_cancel_right, a.property, and_self, ite_true, point, norm_mul,
      w.finite _ _ (hz j).1, w.scale]
    have h' : B * B^D * ‖ρ‖ < 1 * ‖w.u q‖ := by simpa using h
    have h'' := h'.trans_le (mul_le_mul_of_nonneg_right (floor j) (norm_nonneg _))
    have h3 : ‖ρ‖ * B^D < w.p (z j) * ‖w.u q‖ := by
      apply lt_of_mul_lt_mul_left _ bp.le
      linarith only [h'']
    have := mul_lt_mul_of_pos_left h3 (norm_pos_iff.mpr (w.unz a))
    linarith only [this]
  refine lower.not_gt (saving f (fun i => div_nonneg (norm_nonneg _) (pp i).le)
    S D (card_pos.mp (hcard.symm ▸ card_pos.mpr hH)) ss B hb ?_ gain)
  intro i
  by_cases hi : i ∈ S
  · have h1 := one_le_pow₀ hb (n := D)
    exact le_trans (le_mul_of_one_le_right (div_nonneg (norm_nonneg _) (pp i).le) h1)
      ((gain i hi).le.trans hb)
  have hno : ¬ (i.1 = j ∧ i.2.val - q ∈ H) := by
    rintro ⟨he,hm⟩
    exact hi (mem_image.mpr ⟨⟨_,hm⟩,mem_univ _,Prod.ext he.symm (Subtype.ext (sub_add_cancel _ _))⟩)
  unfold f
  rw [div_le_iff₀ (pp i), rows, ite_eq_right hno, point, w.finite _ _ (hz i.1).1, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (bound _) (norm_nonneg _)
end CurveDigits.Frame
