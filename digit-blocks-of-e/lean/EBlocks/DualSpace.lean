module
public import EBlocks.Orthogonal
public import EBlocks.Extremal
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} [Fintype ι] {B T : ℝ}

/-- Block projection associated to an exponent (empty blocks allowed). -/
def blockMap (a : ι → ℕ) (k : ℕ) : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) where
  toFun x i := if a i = k then x i else 0
  map_add' x y := by ext i; by_cases h : a i = k <;> simp [h]
  map_smul' r x := by ext i; by_cases h : a i = k <;> simp [h]

def smallSpan (G : Matrix ι ι ℤ) (a : ι → ℕ) (β : ι → ℝ) (T : ℝ) : Submodule ℚ (ι → ℚ) :=
  span ℚ {x | ∃ y : ι → ℤ, DualSmall G a β T y ∧ x = fun j => (y j:ℚ)}

theorem orthogonal_span (G : Matrix ι ι ℤ) (a : ι → ℕ) (β : ι → ℝ) (z : ι → ℤ)
    (h : ∀ y, DualSmall G a β T y → ∑ i, y i*z i = 0) (x : ι → ℚ)
    (hx : x ∈ smallSpan G a β T) : ∑ i, x i*(z i:ℚ) = 0 := by
  apply Submodule.span_induction (p := fun v _ => ∑ i, v i*(z i:ℚ) = 0) _ _ _ _ hx
  · rintro _ ⟨y,hy,rfl⟩
    dsimp only
    exact_mod_cast h y hy
  · simp
  · intro x y _ _ hx hy
    simp only [Pi.add_apply,add_mul,sum_add_distrib,hx,hy,add_zero]
  · intro r x _ hx
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,hx,mul_zero]

/-- Arithmetic content required of the two orders of approximation. -/
def PadeConclusion (G : Matrix ι ι ℤ) (a : ι → ℕ) (β : ι → ℝ) (B T : ℝ) : Prop :=
  ∃ S : Submodule ℚ (ι → ℚ), splitSpace (blockMap a) S ∧ S ≤ smallSpan G a β T ∧
    ∃ c : ι → ℤ, c ≠ 0 ∧ (fun i => (c i:ℚ)) ∈ S ∧
      ∀ i, |(c i:ℝ)| ≤ exp ((Fintype.card ι:ℝ)^20*B)

theorem single_block {k m : ℕ} (G : Matrix (Fin k × Fin m) (Fin k × Fin m) ℤ)
    (β : Fin k × Fin m → ℝ) (z : Fin m → ℤ)
    (hp : PadeConclusion G (fun i => i.1.val) β B T)
    (h : ∀ y, DualSmall G (fun i => i.1.val) β T y → ∑ i, y i*z i.2 = 0) :
    ∃ c : Fin m → ℤ, c ≠ 0 ∧ (∑ i, c i*z i) = 0 ∧
      ∀ i, |(c i:ℝ)| ≤ exp ((Fintype.card (Fin k × Fin m):ℝ)^20*B) := by
  obtain ⟨S,hs,hle,c,hc,hmem,hsize⟩ := hp
  obtain ⟨⟨j,l⟩,hj⟩ := Function.ne_iff.mp hc
  refine ⟨fun i => c (j,i),fun he => hj (congrFun he l),?_,fun i => hsize (j,i)⟩
  have he := orthogonal_span G (fun i => i.1.val) β (fun i => z i.2) h _
    (hle (hs j.val (Submodule.mem_map_of_mem hmem)))
  rw [Fintype.sum_prod_type,sum_comm] at he
  simp only [blockMap,LinearMap.coe_mk,AddHom.coe_mk,Fin.val_inj,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true] at he
  dsimp only
  exact_mod_cast he

end EBlocks
