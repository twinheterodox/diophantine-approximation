module
public import EBlocks.BasisReduction
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.FractionRing
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical nonZeroDivisors
variable {ρ : Type}

abbrev Fr := FractionRing ℚ[X]

def extendP (ρ : Type) : (ρ → ℚ[X]) →ₗ[ℚ[X]] (ρ → Fr) where
  toFun p i := algebraMap ℚ[X] Fr (p i)
  map_add' _ _ := by ext; simp
  map_smul' r p := by ext; simp [Algebra.smul_def]

theorem saturated {s : Set (ρ → ℚ[X])} {p : ρ → ℚ[X]}
    (h : extendP ρ p ∈ span Fr (extendP ρ '' s)) :
    ∃ r : ℚ[X], r ≠ 0 ∧ r • p ∈ span ℚ[X] s := by
  obtain ⟨r,hr⟩ := multiple_mem_span_of_mem_localization_span ℚ[X]⁰ Fr _ _ h
  rw [Submonoid.smul_def,← map_smul,← Submodule.map_span] at hr
  obtain ⟨q,hq,he⟩ := hr
  have hin : Function.Injective (extendP ρ) :=
    fun u v huv => funext fun i => IsFractionRing.injective ℚ[X] Fr (congrFun huv i)
  exact ⟨r.val,nonZeroDivisors.ne_zero r.property,hin he ▸ hq⟩

variable [Fintype ρ]

def connection (A : Matrix ρ ρ ℚ[X]) (p : ρ → ℚ[X]) :=
  (fun i => derivative (p i)) + A *ᵥ p

theorem conn_scale (A : Matrix ρ ρ ℚ[X]) (r : ℚ[X]) (p : ρ → ℚ[X]) :
    connection A (r • p) = derivative r • p + r • connection A p := by
  funext i
  simp [connection,mulVec_smul,derivative_mul,add_assoc]

theorem conn_stable (A : Matrix ρ ρ ℚ[X]) (s : Set (ρ → ℚ[X]))
    (h : ∀ p ∈ s, extendP ρ (connection A p) ∈ span Fr (extendP ρ '' s))
    (p : ρ → ℚ[X]) (hp : extendP ρ p ∈ span Fr (extendP ρ '' s)) :
    extendP ρ (connection A p) ∈ span Fr (extendP ρ '' s) := by
  let W := span Fr (extendP ρ '' s)
  have hl : ∀ q ∈ span ℚ[X] s, extendP ρ q ∈ W ∧ extendP ρ (connection A q) ∈ W := by
    intro q hq
    induction hq using span_induction with
    | mem x hx => exact ⟨subset_span ⟨x,hx,rfl⟩,h _ hx⟩
    | zero =>
      have he : connection A 0 = 0 := by ext; simp [connection]
      simp [he]
    | add x y _ _ hx hy =>
      have he : connection A (x+y) = connection A x + connection A y := by
        funext i; simp [connection,mulVec_add]; abel
      rw [he,map_add,map_add]
      exact ⟨add_mem hx.1 hy.1,add_mem hx.2 hy.2⟩
    | smul r x _ hx =>
      rw [conn_scale,map_add,map_smul,map_smul,map_smul]
      exact ⟨W.smul_of_tower_mem _ hx.1,add_mem (W.smul_of_tower_mem _ hx.1)
        (W.smul_of_tower_mem _ hx.2)⟩
  obtain ⟨r,hr,hm⟩ := saturated hp
  have hd := (hl _ hm).2
  rw [conn_scale,map_add,map_smul,map_smul] at hd
  have he := (W.add_mem_iff_right (W.smul_of_tower_mem (derivative r) hp)).mp hd
  rw [Algebra.smul_def] at he
  have hz : algebraMap ℚ[X] Fr r ≠ 0 := fun h => hr (IsFractionRing.injective ℚ[X] Fr (h.trans (map_zero _).symm))
  exact (W.smul_mem_iff hz).mp he

end EBlocks
