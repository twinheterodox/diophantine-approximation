module
public import EBlocks.LeadMinor
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι ρ : Type} {M : ℕ} {V : Submodule ℚ (Fin M × ι → ℚ)}
  {H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)}

def below (V : Submodule ℚ (Fin M × ι → ℚ)) (n : ℕ) : Submodule ℚ (Fin M × ι → ℚ) where
  carrier := {x | x ∈ V ∧ ∀ q : Fin M, n ≤ q.val → rowAt x q = 0}
  zero_mem' := ⟨zero_mem _,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hh⟩ ⟨hy,hg⟩
    refine ⟨add_mem hx hy,fun q hq => ?_⟩
    change rowAt x q + rowAt y q = _
    rw [hh q hq,hg q hq,add_zero]
  smul_mem' := by
    rintro r x ⟨hx,hh⟩
    refine ⟨V.smul_mem _ hx,fun q hq => ?_⟩
    change r • rowAt x q = _
    rw [hh q hq,smul_zero]

theorem poly_degree {x : Fin M × ι → ℚ} (d : ℕ)
    (hx : ∀ q : Fin M, d < q.val → rowAt x q = 0) (j : ρ) :
    (polyCol H x j).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro q _
  by_cases h : d < q.val
  · change (C (H (rowAt x q) j) * monF q).natDegree ≤ _
    simp [hx q h]
  · simp only [monF,← mul_assoc,← map_mul]
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

theorem poly_coeff (H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ)) (x : Fin M × ι → ℚ) (q : Fin M) (j : ρ) :
    (polyCol H x j).coeff q = H (rowAt x q) j * (q.val.factorial:ℚ)⁻¹ := by
  rw [polyCol,finsetSum_coeff,sum_eq_single q]
  · simp [monF,coeff_C_mul]; exact Or.inl rfl
  · intro r _ hr
    simp [monF,coeff_C_mul,coeff_X_pow,Fin.val_ne_of_ne (Ne.symm hr)]
  · simp

def leadMap (V : Submodule ℚ (Fin M × ι → ℚ)) (H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ))
    (q : Fin M) : below V (q.val+1) →ₗ[ℚ] (ρ → ℚ) where
  toFun x := (q.val.factorial:ℚ)⁻¹ • H (rowAt x.val q)
  map_add' x y := by
    change _ • H (rowAt x.val q + rowAt y.val q) = _
    rw [map_add,smul_add]
  map_smul' r x := by
    change _ • H (r • rowAt x.val q) = _
    rw [map_smul,smul_comm]; rfl

theorem leading_eq (V : Submodule ℚ (Fin M × ι → ℚ)) (H : (ι → ℚ) →ₗ[ℚ] (ρ → ℚ))
    (q : Fin M) : (leadMap V H q : below V (q.val+1) → ρ → ℚ) =
      fun x j => (polyCol H x.val j).coeff q := by
  ext x j
  rw [poly_coeff,mul_comm]
  rfl

end EBlocks
