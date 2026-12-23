module
public import EBlocks.Wide
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {v : ι → ℝ} {N d : ℕ} {H D : ℝ}

theorem affine_int (c : ι → ℤ) (hc : ∀ i, |(c i:ℝ)| ≤ exp H + N + 3)
    (he : |∑ i, (c i:ℝ)*v i| ≤ (N+3:ℝ)*exp (H-D)) :
    (fun i => (c i:ℝ)) ∈ affineSpan v N H D := by
  have ha : Acceptable v N H D 0 c := by
    refine ⟨fun i => ?_,hc,?_⟩
    · simp; positivity
    · simpa using he
  exact subset_span ⟨⟨(0,c),ha⟩,by ext; simp⟩

theorem affine_shift (r : Fin (d+1)) (x : ι → ℝ) :
    exp 1 ^ r.val • place (0 : Fin (d+1)) x - place r x ∈ affineSpan (wide v d) N H D := by
  induction r using Fin.induction with
  | zero => simp
  | succ i ih =>
    have step (j : ι) :
        exp 1 • place i.castSucc (Pi.single j 1) - place i.succ (Pi.single j 1) ∈
          affineSpan (wide v d) N H D := by
      let c : Fin (d+1) × ι → ℤ := Pi.single (i.castSucc,j) 1
      let a : Fin (d+1) × ι → ℤ := Pi.single (i.succ,j) 1
      have hb (l z : Fin (d+1) × ι) : |(((Pi.single l 1 : Fin (d+1) × ι → ℤ) z):ℝ)| ≤ exp H + N + 3 := by
        by_cases h : z = l <;> simp [h] <;> linarith [exp_pos H,Nat.cast_nonneg (α := ℝ) N]
      have ha : Acceptable (wide v d) N H D c a := by
        refine ⟨hb _,hb _,?_⟩
        simp only [sub_mul,sum_sub_distrib,mul_assoc (exp 1),← mul_sum]
        simp [c,a,Pi.single_apply,wide,mul_left_comm]
        rw [exp_add,mul_assoc,sub_self,abs_zero]
        positivity
      apply neg_mem_iff.mp
      refine subset_span ⟨⟨(c,a),ha⟩,?_⟩
      ext z
      simp [a,c,place,Pi.single_apply]
      grind
    have hx : x = ∑ j, x j • (Pi.single j 1 : ι → ℝ) := by
      ext j; simp [Finset.sum_apply,Pi.single_apply]
    have hg : exp 1 • place i.castSucc x - place i.succ x ∈ affineSpan (wide v d) N H D := by
      rw [hx,map_sum,map_sum,Finset.smul_sum,← sum_sub_distrib]
      apply Submodule.sum_mem
      intro j _
      rw [map_smul,map_smul,smul_comm,← smul_sub]
      exact Submodule.smul_mem _ _ (step j)
    simpa [smul_sub,smul_smul,pow_succ',Fin.val_succ] using
      add_mem (Submodule.smul_mem _ (exp 1) ih) hg

theorem useful_int (c : Fin (d+1) → ι → ℤ)
    (hc : ∀ r i, |(c r i:ℝ)| ≤ exp H + N + 3)
    (he : |∑ i, (∑ r, exp 1 ^ r.val * (c r i:ℝ))*v i| ≤ (N+3:ℝ)*exp (H-D)) :
    (fun i => ∑ r, exp 1 ^ r.val * (c r i:ℝ)) ∈ useful v d N H D := by
  let x := fun r i => (c r i:ℝ)
  have ha : (fun z : Fin (d+1) × ι => (c z.1 z.2:ℝ)) ∈ affineSpan (wide v d) N H D := by
    refine affine_int (v := wide v d) (fun z : Fin (d+1) × ι => c z.1 z.2) (fun z => hc _ _) ?_
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_mul] at he
    rw [sum_comm] at he
    simpa [wide,mul_assoc,mul_left_comm] using he
  have hb : (∑ r, place r (x r)) ∈ affineSpan (wide v d) N H D := by
    convert ha using 1
    ext z
    simp [Finset.sum_apply,place,x]
  have h := add_mem (Submodule.sum_mem (affineSpan (wide v d) N H D)
    (t := univ) (fun r _ => affine_shift (v := v) (N := N) (H := H) (D := D) r (x r))) hb
  rw [sum_sub_distrib,sub_add_cancel] at h
  have eq : (fun i => ∑ r, exp 1 ^ r.val * (c r i:ℝ)) = ∑ r, exp 1 ^ r.val • x r := by
    ext i; simp [Finset.sum_apply,x]
  rw [useful,mem_comap,eq,map_sum]
  simpa only [map_smul] using h

end EBlocks
