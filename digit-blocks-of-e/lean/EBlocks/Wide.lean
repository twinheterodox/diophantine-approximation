module
public import EBlocks.Layers
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι R : Type} [Fintype ι] [Fintype R] {N d : ℕ} {H D : ℝ}

def affineSpan (v : ι → ℝ) (N : ℕ) (H D : ℝ) :=
  span ℝ (Set.range fun u : {p : (ι → ℤ) × (ι → ℤ) // Acceptable v N H D p.1 p.2} =>
    fun i => (u.val.2 i:ℝ) - exp 1*u.val.1 i)

theorem affine_supply (v : ι → ℝ) (μ : R → ι)
    (hn : 100 ≤ N) (hh : 1 ≤ H) (hi : Fintype.card ι ≤ N) :
    (affineSpan v N H D).comap (leftSide μ).mulVecLin ≤ span ℝ (boundedRows v μ N H D) := by
  let a := fun u : {p : (ι → ℤ) × (ι → ℤ) // Acceptable v N H D p.1 p.2} =>
    fun i => (u.val.2 i:ℝ) - exp 1*u.val.1 i
  obtain ⟨s,hl,hs⟩ := basis_indices a
  let : Finite s := hl.finite
  let := Fintype.ofFinite s
  have hk : Fintype.card s ≤ N := by
    apply le_trans _ hi
    simpa using hl.fintype_card_le_finrank
  let c := fun u : s => u.val.val.1
  let b := fun u : s => u.val.val.2
  have he : affineSpan v N H D = LinearMap.range (rightSide c b).mulVecLin := by
    rw [Matrix.range_mulVecLin]
    have hcol : (rightSide c b).col = fun i : s => a i.val := by
      ext i j; exact right_apply c b j i
    rw [hcol,hs]; rfl
  rw [he]
  exact projects_rows μ (c := c) (a := b) (fun j => j.val.property) hn hh hk hi

def wide (v : ι → ℝ) (d : ℕ) (z : Fin (d+1) × ι) := exp 1 ^ z.1.val * v z.2

def place (r : Fin (d+1)) : (ι → ℝ) →ₗ[ℝ] (Fin (d+1) × ι → ℝ) where
  toFun x z := if z.1 = r then x z.2 else 0
  map_add' x y := by ext z; simp; split <;> simp
  map_smul' a x := by ext z; simp

def useful (v : ι → ℝ) (d N : ℕ) (H D : ℝ) :=
  (affineSpan (wide v d) N H D).comap (place 0)

theorem wide_supply (v : ι → ℝ) (μ : R → ι)
    (hn : 100 ≤ N) (hh : 1 ≤ H) (hi : (d+1)*Fintype.card ι ≤ N) :
    Fintype.card R + finrank ℝ (useful v d N H D) ≤
      finrank ℝ (span ℝ (boundedRows v μ N H D)) + Fintype.card ι := by
  let f := fun i => ((0 : Fin (d+1)),μ i)
  have he : (leftSide f).mulVecLin = (place 0).comp (leftSide μ).mulVecLin := by
    ext x z
    simp [leftSide,place,f]
    grind
  have hb : boundedRows (wide v d) f N H D = boundedRows v μ N H D := by
    simp [boundedRows,wide,f]
  have h := affine_supply (D := D) (wide v d) f hn hh (by simpa using hi)
  rw [hb,he] at h
  exact (preimage_cost (leftSide μ).mulVecLin (useful v d N H D)).trans
    (Nat.add_le_add_right (Submodule.finrank_mono h) _)

end EBlocks
