module
public import CurveDigits.Frame
@[expose] public section
noncomputable section
namespace CurveDigits.Frame
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {F : Periods} {w : CurveDigits.Frame}

theorem independentRows (A : Matrix ι ι ℂ) (r : ι → ι → Prop) (irr : ∀ i, ¬r i i)
    (trans : ∀ i j k, r i j → r j k → r i k) (diag : ∀ i, A i i ≠ 0)
    (tri : ∀ i j, i ≠ j → A i j ≠ 0 → r j i) :
    LinearIndependent ℂ A.row := by
  rw [Fintype.linearIndependent_iff]
  intro f rel i
  by_contra hi
  let T := univ.filter (fun j => f j ≠ 0)
  let below (j : ι) := univ.filter fun k => r k j
  obtain ⟨j,hj,best⟩ := exists_max_image T (fun j => (below j).card)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  change ∑ i, f i • (fun k => A i k) = (0 : ι → ℂ) at rel
  have eq := congrFun rel j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at eq
  rw [sum_eq_single j] at eq
  · exact mul_ne_zero (mem_filter.mp hj).2 (diag j) eq
  · intro k hk hkj
    by_contra h
    have lt := tri k j hkj (right_ne_zero_of_mul h)
    have sub : below j ⊂ below k := by
      refine ⟨fun a ha => mem_filter.mpr ⟨mem_univ _,trans a j k (mem_filter.mp ha).2 lt⟩,?_⟩
      intro sub
      exact irr j (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ j,lt⟩))).2
    exact (card_lt_card sub).not_ge (best k (mem_filter.mpr ⟨hk,left_ne_zero_of_mul h⟩))
  · simp

theorem rowCoefficients {X : ι → w.Ω} {s : Set ι} {y : w.Ω} (h : w.Comb F (X '' s) y) :
    ∃ a : ι → ℂ, (∀ i, a i ∈ F) ∧ (∀ i, i ∉ s → a i = 0) ∧
      (∑ i, w.c (a i) * X i) = y := by
  induction h with
  | zero => exact ⟨fun _ => 0,by simp⟩
  | @term a x ha hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    refine ⟨fun i => if j = i then a else 0, fun i => ?_, fun i hi => ?_,?_⟩
    · dsimp only; split <;> simp [ha]
    · simp [show j ≠ i by rintro rfl; contradiction]
    · simp [apply_ite w.c,ite_mul]
  | add _ _ h k =>
    obtain ⟨a,ha,sa,ea⟩ := h
    obtain ⟨b,hb,sb,eb⟩ := k
    refine ⟨fun i => a i+b i,fun i => F.add_mem (ha i) (hb i),
      fun i hi => by simp [sa i hi,sb i hi],?_⟩
    simp only [map_add,add_mul,sum_add_distrib,ea,eb]

theorem matrixRows (X Y : ι → w.Ω) (r : ι → ι → Prop)
    (irr : ∀ i, ¬r i i) (trans : ∀ i j k, r i j → r j k → r i k)
    (rows : ∀ i, ∃ a : ℂ, a ∈ F ∧ a ≠ 0 ∧
      w.Comb F (X '' {j | r j i}) (Y i - w.c a * X i)) :
    ∃ A : Matrix ι ι ℂ, LinearIndependent ℂ A.row ∧ (∀ i j, A i j ∈ F) ∧
      (∀ i, A i i ≠ 0) ∧ ∀ i, (∑ j, w.c (A i j) * X j) = Y i := by
  choose a ha nz row using rows
  choose b hb sb eb using fun i => rowCoefficients (row i)
  let A : Matrix ι ι ℂ := Matrix.of fun i j => b i j + if i = j then a i else 0
  have diag (i : ι) : A i i ≠ 0 := by simp [A,sb i i (irr i),nz]
  refine ⟨A,independentRows A r irr trans diag ?_,?_,diag,?_⟩
  · intro i j h ne
    by_contra no
    exact ne (by simp [A,h,sb i j no])
  · intro i j
    apply F.add_mem (hb i j)
    split <;> simp [ha]
  intro i
  simp [A,map_add,apply_ite w.c, add_mul,ite_mul,sum_add_distrib,eb]
end CurveDigits.Frame
