module
public import EBlocks.RealRank
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {N d : ℕ} {H T D : ℝ} {v : ι → ℝ}

theorem useful_constant (c : ι → ℤ) (hc : ∀ i, |(c i:ℝ)| ≤ exp H)
    (he : |∑ i, (c i:ℝ)*v i| ≤ exp (H-D)) :
    (fun i => (c i:ℝ)) ∈ useful v d N H D := by
  let a : Fin (d+1) → ι → ℤ := fun r => if r = 0 then c else 0
  have h (r i) : |(a r i:ℝ)| ≤ exp H + N + 3 := by
    by_cases h : r = 0
    · simp [a,h]; linarith [hc i,Nat.cast_nonneg (α := ℝ) N]
    · simp [a,h]; positivity
  have b : (fun i => ∑ r, exp 1 ^ r.val * (a r i:ℝ)) = fun i => (c i:ℝ) := by
    ext i; simp [a,ite_apply]
  rw [← b]
  apply useful_int _ h
  simp_rw [congrFun b]
  exact he.trans (le_mul_of_one_le_left (exp_pos _).le (by linarith [Nat.cast_nonneg (α := ℝ) N]))

theorem useful_discard (S U : Set ι) (hh : 1 ≤ H) (hd : D ≤ T)
    (hu : ∀ i ∈ U, |v i| ≤ exp (-D)) (x : ι → ℚ) (hx : x ∈ discard (relations v T H) S U) :
    extendVec ℝ x ∈ useful v d N H D := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  clear hx
  rw [map_add]
  apply add_mem
  · have hr := ha.2
    unfold relations at hr
    clear ha
    induction hr using span_induction with
    | mem _ h =>
      obtain ⟨c,hc,rfl⟩ := h
      simpa [extendVec] using useful_constant (N := N) (d := d) (v := v) c hc.1
        (hc.2.trans (exp_le_exp.mpr (show H-T ≤ H-D by linarith)))
    | zero => simp
    | add _ _ _ _ h g => rw [map_add]; exact add_mem h g
    | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_of_tower_mem _ _ h
  · unfold axes at hb
    induction hb using span_induction with
    | mem _ h =>
      obtain ⟨j,hj,rfl⟩ := h
      let c : ι → ℤ := Pi.single j 1
      have hc (i) : |(c i:ℝ)| ≤ exp H := by
        by_cases e : i = j <;> simp [c,e,Real.one_le_exp (by linarith : 0 ≤ H),(exp_pos H).le]
      have h : |∑ i, (c i:ℝ)*v i| ≤ exp (H-D) := by
        simpa [c,Pi.single_apply] using (hu j hj.2).trans
          (exp_le_exp.mpr (show -D ≤ H-D by linarith))
      convert useful_constant (N := N) (d := d) c hc h using 1
      ext i; simp [extendVec,c,Pi.single_apply]; split <;> simp
    | zero => simp
    | add _ _ _ _ h g => rw [map_add]; exact add_mem h g
    | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_of_tower_mem _ _ h

end EBlocks
