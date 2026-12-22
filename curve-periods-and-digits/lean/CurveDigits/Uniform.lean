module
public import CurveDigits.Cost
public import CurveDigits.Descent
@[expose] public section
noncomputable section
namespace CurveDigits.Frame
open Finset Submodule
open scoped Classical
variable (w : Frame) {ι : Type} [Fintype ι]

theorem coefficients {Z : Finset w.Ω} (x : ι → w.Ω) (hx : ∀ i, x i ∈ w.space Z) :
    ∃ (T : Finset w.G) (a : ι → Z → w.G → ℚ),
      (∀ i, x i = w.form (fun z : Z => z.val) T (fun j g => a i j g)) ∧
      ∀ g ∈ T, ∃ i j, a i j g ≠ 0 := by
  choose U hU using fun i => w.support (hx i)
  let V := univ.biUnion U
  have hs (i : ι) : x i ∈ w.slice Z V :=
    w.inc Z (subset_biUnion_of_mem U (mem_univ i)) (hU i)
  choose c hc using fun i => (mem_span_range_iff_exists_fun ℚ).mp (hs i)
  let a (i : ι) (j : Z) (g : w.G) := if h : g ∈ V then c i (j,⟨g,h⟩) else 0
  let T := V.filter fun g => ∃ i j, a i j g ≠ 0
  refine ⟨T,a,?_,fun _ h => (mem_filter.mp h).2⟩
  intro i
  rw [← hc i, form, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  let f (g : w.G) := (a i j g : w.Ω) * (j.val * w.u g)
  calc
    _ = ∑ g ∈ V, f g := by
      rw [← sum_attach V]
      apply sum_congr rfl
      intro g _
      simp [a, f, g.property, point, Rat.smul_def]
    _ = ∑ g ∈ T, f g := by
      symm
      apply sum_subset (filter_subset _ _)
      intro g hg h
      have e : a i j g = 0 := by
        by_contra ne
        exact h (mem_filter.mpr ⟨hg,i,j,ne⟩)
      simp [f,e]
    _ = _ := by
      rw [← sum_attach]
      simp [f]

theorem budget {Z : Finset w.Ω} (free : w.free Z)
    (hz : ∀ z ∈ Z, z ∈ w.L ∧ w.integral z) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i : Z, ‖i.val‖ ≤ B ∧ ‖i.val‖ ≤ B * w.p i.val ∧ 1 ≤ w.p i.val * B := by
  have pos (i : Z) : 0 < w.p i.val := by
    apply w.positive _ (hz _ i.property).1
    have := (free {0}).ne_zero (i,⟨0,mem_singleton_self _⟩)
    simpa [point,w.origin] using this
  obtain ⟨K,hK⟩ := (Set.finite_range (fun i : Z =>
    max ‖i.val‖ (max (‖i.val‖/w.p i.val) (1/w.p i.val)))).bddAbove
  refine ⟨max 1 K,le_max_left ..,fun i => ?_⟩
  have h := (hK (Set.mem_range_self i)).trans (le_max_right 1 K)
  rw [max_le_iff,max_le_iff,div_le_iff₀ (pos i),div_le_iff₀ (pos i),mul_comm (max 1 K)] at h
  exact ⟨h.1,by rw [mul_comm]; exact h.2.1,h.2.2⟩

theorem uniform {F : Periods} (st : w.Subspace F) (β : ι → ℂ) (mem : ∀ i, β i ∈ F)
    (ind : LinearIndependent ℚ β) (Z : Finset w.Ω) (free : w.free Z)
    (hz : ∀ z ∈ Z, z ∈ w.L ∧ w.integral z) :
    ∃ K : ℝ, ∀ x : ι → w.Ω, (∀ i, x i ∈ w.space Z) →
      ∀ i, ‖x i‖ ≤ K * ‖∑ k, w.c (β k) * x k‖ := by
  obtain ⟨B,hb,cap⟩ := w.budget free hz
  let z : Z → w.Ω := Subtype.val
  refine ⟨B * (B * B^(Fintype.card Z * 2)),fun x hx i => ?_⟩
  have bp : 0 < B := by linarith
  obtain ⟨T,a,ha,active⟩ := w.coefficients x hx
  rcases T.eq_empty_or_nonempty with rfl|hT
  · rw [ha i]
    simp only [form, Fintype.sum_prod_type]
    simp
    positivity
  obtain ⟨q,hq,hmax⟩ := T.exists_max_image id hT
  obtain ⟨l,j,hj⟩ := active q hq
  let c (t : Z) (g : w.G) := ∑ k, (a k t g : ℂ) * β k
  have hc (t : Z) (g : w.G) : c t g ∈ F :=
    F.sum_mem fun k _ => F.mul_mem (F.algebraMap_mem _) (mem _)
  have pivot : c j q ≠ 0 := by
    intro eq
    exact hj (Fintype.linearIndependent_iff.mp ind (fun k => a k j q)
      (by simpa [Rat.smul_def] using eq) l)
  have he : ∑ k, w.c (β k) * x k = w.form z T c := by
    simp_rw [ha, form, Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    simp only [c, map_sum, sum_mul, map_mul, map_ratCast]
    apply sum_congr rfl
    intro k _
    unfold z
    ring
  have he' := w.estimate st z (fun t => hz _ t.property) free B hb
    (fun t => (cap t).2.1) (fun t => (cap t).2.2) T c hc j q hq hmax pivot
  rw [he,mul_assoc,ha i]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he' bp.le)
  apply w.boundSum _ _ (by positivity)
  intro t _
  by_cases e : a i t.1 t.2 = 0
  · simp only [e, Rat.cast_zero, map_zero, zero_mul, norm_zero]; positivity
  rw [norm_mul, w.trivial _ (by dsimp; exact_mod_cast e), one_mul, norm_mul]
  exact mul_le_mul (cap t.1).1 (w.compat (hmax _ t.2.property)) (norm_nonneg _) bp.le
end CurveDigits.Frame
