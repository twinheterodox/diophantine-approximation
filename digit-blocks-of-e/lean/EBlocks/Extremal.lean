module
public import EBlocks.Orbit
public import Mathlib.Order.Int.LeastGreatest
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module Submodule
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

def splitSpace (proj : κ → V →ₗ[ℚ] V) (S : Submodule ℚ V) : Prop :=
  ∀ j, S.map (proj j) ≤ S

/-- Weights are the successive drops of the unperturbed weights in units
of 1/1024. The maps are the prefix maps. -/
def rowCost (F : ι → V →ₗ[ℚ] V) (w : ι → ℕ) (S : Submodule ℚ V) : ℤ :=
  ∑ i, (w i:ℤ) * finrank ℚ (S.map (F i))

/-- Deficit multiplied by 2048 times the ambient dimension. -/
def score (F : ι → V →ₗ[ℚ] V) (w : ι → ℕ) (S : Submodule ℚ V) : ℤ :=
  2 * (finrank ℚ V : ℤ) * (1024 * (finrank ℚ S : ℤ) - rowCost F w S) - finrank ℚ S

variable (F : ι → V →ₗ[ℚ] V) (w : ι → ℕ)

theorem score_supermodular (S T : Submodule ℚ V) :
    score F w S + score F w T ≤ score F w (S ⊔ T) + score F w (S ⊓ T) := by
  have hcost : rowCost F w (S ⊔ T) + rowCost F w (S ⊓ T) ≤ rowCost F w S + rowCost F w T := by
    unfold rowCost
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add, ← mul_add, Submodule.map_sup]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hin : (S ⊓ T).map (F i) ≤ S.map (F i) ⊓ T.map (F i) :=
      le_inf (map_mono inf_le_left) (map_mono inf_le_right)
    exact_mod_cast (Nat.add_le_add_left (Submodule.finrank_mono hin) _).trans_eq
      (Submodule.finrank_sup_add_finrank_inf_eq (S.map (F i)) (T.map (F i)))
  have dim : (finrank ℚ (S ⊔ T : Submodule ℚ V) : ℤ) + finrank ℚ (S ⊓ T : Submodule ℚ V)
      = finrank ℚ S + finrank ℚ T := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq S T
  unfold score
  rw [sub_add_sub_comm, sub_add_sub_comm, ← mul_add, ← mul_add,
    sub_add_sub_comm, sub_add_sub_comm, ← mul_add, ← mul_add, dim]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub_left hcost _) (by positivity)) le_rfl

theorem equal_dimensions (S T : Submodule ℚ V) (h : score F w S = score F w T) :
    finrank ℚ S = finrank ℚ T := by
  let d (A : Submodule ℚ V) : ℤ := 1024 * (finrank ℚ A : ℤ) - rowCost F w A
  have eq : 2 * (finrank ℚ V : ℤ) * (d S - d T) = (finrank ℚ S : ℤ) - finrank ℚ T := by
    unfold score at h
    unfold d
    linarith
  have hs := S.finrank_le
  have ht := T.finrank_le
  rcases lt_trichotomy (d S) (d T) with hlt|he|hgt
  · have hp := mul_le_mul_of_nonneg_left (show d S - d T ≤ -1 by omega)
      (show 0 ≤ 2 * (finrank ℚ V : ℤ) by positivity)
    rw [eq] at hp
    omega
  · rw [he,sub_self,mul_zero] at eq
    omega
  · have hp := mul_le_mul_of_nonneg_left (show 1 ≤ d S - d T by omega)
      (show 0 ≤ 2 * (finrank ℚ V : ℤ) by positivity)
    rw [eq] at hp
    omega

theorem extremal (proj : κ → V →ₗ[ℚ] V)
    (h : rowCost F w ⊤ < 1024 * (finrank ℚ V : ℤ)) :
    ∃! S : Submodule ℚ V, splitSpace proj S ∧ 0 < score F w S ∧
      ∀ T, splitSpace proj T → score F w T ≤ score F w S := by
  have top : splitSpace proj ⊤ := fun _ => le_top
  have nonneg (S : Submodule ℚ V) : 0 ≤ rowCost F w S :=
    sum_nonneg fun _ _ => by positivity
  have pos : 0 < score F w ⊤ := by
    rw [score, finrank_top]
    have ht := nonneg ⊤
    have hu : 0 < (finrank ℚ V : ℤ) := by omega
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ 1024 * (finrank ℚ V : ℤ) - rowCost F w ⊤ by omega)
      (show 0 ≤ 2 * (finrank ℚ V : ℤ) by positivity)
    linarith
  let P (z : ℤ) := ∃ S, splitSpace proj S ∧ score F w S = z
  have bound : ∃ b, ∀ z, P z → z ≤ b := by
    refine ⟨2 * (finrank ℚ V:ℤ) * (1024 * finrank ℚ V), ?_⟩
    rintro _ ⟨S,_,rfl⟩
    unfold score
    apply (sub_le_self _ (by positivity)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := nonneg S
    have := S.finrank_le
    omega
  obtain ⟨_,⟨S,hs,rfl⟩,hm⟩ := Int.exists_greatest_of_bdd bound ⟨_,⊤,top,rfl⟩
  have maxS (A) (ha : splitSpace proj A) := hm _ ⟨A,ha,rfl⟩
  refine ⟨S, ⟨hs,pos.trans_le (maxS ⊤ top),maxS⟩, ?_⟩
  rintro T ⟨ht,_,maxT⟩
  have hu : splitSpace proj (S ⊔ T) := by
    intro j
    rw [Submodule.map_sup]
    exact sup_le_sup (hs j) (ht j)
  have hi : splitSpace proj (S ⊓ T) := fun j =>
    le_inf ((map_mono inf_le_left).trans (hs j)) ((map_mono inf_le_right).trans (ht j))
  have he : score F w T = score F w S := le_antisymm (maxS T ht) (maxT S hs)
  have hx : score F w (S ⊔ T) = score F w S := by
    linarith [score_supermodular F w S T,maxS (S ⊔ T) hu,maxS (S ⊓ T) hi]
  have es : S = S ⊔ T := Submodule.eq_of_le_of_finrank_le le_sup_left
    (equal_dimensions F w _ _ hx).le
  have et : T = S ⊔ T := Submodule.eq_of_le_of_finrank_le le_sup_right
    (equal_dimensions F w _ _ (hx.trans he.symm)).le
  exact et.trans es.symm

end EBlocks
