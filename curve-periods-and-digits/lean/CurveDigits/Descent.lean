module
public import CurveDigits.Space
@[expose] public section
noncomputable section
namespace CurveDigits.Frame
open Finset Submodule
open scoped Classical
variable (w : Frame)

abbrev free (Z : Finset w.Ω) :=
  ∀ J : Finset w.G, LinearIndependent ℚ (w.point (fun z : Z => z.val) J)

/-- A single relation on a single support eliminates one weight at
*every* precision. We multiply all outputs by the same nonzero factor. -/
theorem descend (Z : Finset w.Ω) (h : ¬ w.free Z) :
    ∃ j ∈ Z, ∃ r : w.Ω, r ≠ 0 ∧ ∀ x ∈ w.approx Z, r*x ∈ w.approx (Z.erase j) := by
  unfold free at h
  simp only [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨J,c,he,⟨j,g⟩,hne⟩ := h
  let R (i : Z) := ∑ t : J, c (i,t) • w.u t.val
  have hr : R j ≠ 0 := by
    have hi := linearIndependent_iff_finset_linearIndependent.mp w.independent J
    exact fun hz => hne (Fintype.linearIndependent_iff.mp hi (fun t => c (j,t)) hz g)
  have eq : ∑ i : Z, R i * i.val = 0 := by
    rw [Fintype.sum_prod_type] at he
    simp only [R, sum_mul, smul_mul_assoc]
    simpa only [point, mul_comm (w.u _) _] using he
  let A := w.space (Z.erase j.val)
  have other (i : Z) (hi : i ≠ j) (k : Z) : R k * i.val ∈ A := by
    unfold R
    rw [sum_mul]
    apply Submodule.sum_mem
    intro t _
    rw [smul_mul_assoc, mul_comm]
    exact A.smul_mem _ (w.atom (mem_erase.mpr ⟨fun e => hi (Subtype.ext e),i.property⟩) _)
  have allZ (z : w.Ω) (hz : z ∈ Z) : R j * z ∈ A := by
    let i : Z := ⟨z,hz⟩
    by_cases e : i = j
    · have ej : z = j.val := congrArg Subtype.val e
      rw [ej]
      have hs : ∑ k ∈ univ.erase j, R k * k.val ∈ A :=
        A.sum_mem (fun k hk => other k (mem_erase.mp hk).1 k)
      rw [sum_erase_eq_sub (mem_univ j),eq,zero_sub] at hs
      exact A.neg_mem_iff.mp hs
    exact other i e j
  refine ⟨_,j.property,R j,hr,?_⟩
  apply Set.MapsTo.closure (f := (R j * ·)) _ (continuous_const.mul continuous_id)
  intro x hx
  change R j * x ∈ A
  change x ∈ w.space Z at hx
  induction hx using span_induction with
  | mem x h =>
    obtain ⟨z,hz,g,rfl⟩ := h
    rw [← mul_assoc]
    exact w.shifts (allZ _ hz) g
  | zero => simp
  | add _ _ _ _ h k => rw [mul_add]; exact A.add_mem h k
  | smul _ _ _ h => rw [mul_smul_comm]; exact A.smul_mem _ h

theorem normalize {ι : Type} [Fintype ι] {x : ι → w.Ω} (hx : ∀ i, w.Good (x i)) :
    ∃ Z : Finset w.Ω, w.free Z ∧ (∀ z ∈ Z, z ∈ w.L ∧ w.integral z) ∧
      ∃ r : w.Ω, r ≠ 0 ∧ ∀ i, r * x i ∈ w.approx Z := by
  obtain ⟨Z,hZ,h⟩ := w.cover hx
  obtain ⟨b,hb,hbL,hint⟩ := w.clear Z hZ
  let V := Z.image (b * ·)
  have map : Set.MapsTo (b * ·) (w.space Z : Set w.Ω) (w.space V) := by
    intro y hy
    change y ∈ w.space Z at hy
    change b*y ∈ w.space V
    induction hy using span_induction with
    | mem y hy =>
      obtain ⟨z,hz,g,rfl⟩ := hy
      rw [← mul_assoc]
      exact w.atom (mem_image_of_mem _ hz) _
    | zero => simp
    | add _ _ _ _ h k => rw [mul_add]; exact add_mem h k
    | smul _ _ _ h => rw [mul_smul_comm]; exact smul_mem _ _ h
  have v : ∀ i, b * x i ∈ w.approx V :=
    fun i => map.closure (continuous_const.mul continuous_id) (h i)
  have hv : ∀ z ∈ V, z ∈ w.L ∧ w.integral z := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    exact ⟨w.L.mul_mem hbL (hZ _ ht),hint _ ht⟩
  clear map hint hZ h hbL
  clear_value V
  induction V using Finset.strongInductionOn generalizing b with
  | _ V ih =>
    by_cases e : w.free V
    · exact ⟨V,e,hv,b,hb,v⟩
    obtain ⟨j,hj,r,hr,h⟩ := w.descend V e
    exact ih (V.erase j) (erase_ssubset hj) (r*b) (mul_ne_zero hr hb)
      (fun i => by rw [mul_assoc]; exact h _ (v i))
      (fun z hz => hv z (mem_of_mem_erase hz))
end CurveDigits.Frame
