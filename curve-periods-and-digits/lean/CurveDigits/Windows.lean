module
public import CurveDigits.Series
@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter
open scoped Classical

/-- Chen Lemma 2.1 for finite rational alphabets at 1/b. With b, C and
the alphabet fixed, D bounds the number of weights, their sizes, the base
in the denominator bound, and start multiplicity in each aligned window. -/
def FactorLemma : Prop :=
  ∀ (b C : ℕ) (A : Finset ℚ), 2 ≤ b → 1 ≤ C → ∃ D : ℕ, 1 ≤ D ∧
    ∀ (a : ℕ → ℚ) (n M : ℕ), (∀ i, a i ∈ A) → 2 ≤ n → n ≤ M → blocks a M n ≤ C*n →
    ∃ (y : Fin D → ℝ) (N : ℕ) (t : Fin N → Fin D) (s : Fin N → ℕ),
      (∀ j, |y j| ≤ D ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ D^n ∧ ∃ z : ℤ, y j * m = z) ∧
      (∀ l, (univ.filter (fun i => s i / n = l)).card ≤ D) ∧
      (∑ i ∈ range M, (a i : ℝ) * ((b : ℝ)⁻¹)^i) = ∑ i, y (t i) * ((b : ℝ)⁻¹)^(s i)

theorem window {D N : ℕ} (b n l : ℕ) (y : Fin D → ℝ) (t : Fin N → Fin D)
    (s : Fin N → ℕ) (h : (univ.filter (fun i => s i / n = l)).card ≤ D) :
    ∃ (e : Fin (D*D) → ℤ) (u : Fin (D*D) → ℕ),
      (∀ j, |(e j : ℝ)| ≤ 1 ∧ l*n ≤ u j) ∧
      (∑ i ∈ univ.filter (fun i => s i / n = l), y (t i) * ((b : ℝ)⁻¹)^(s i)) =
      ∑ j, y (finProdFinEquiv.symm j).1 * (e j * ((b : ℝ)⁻¹)^(u j)) := by
  let T := univ.filter (fun i => s i / n = l)
  let rank := fun i : T => Fin.castLEEmb h (T.equivFin i)
  let g := fun i : T => finProdFinEquiv (t i,rank i)
  have inject : Function.Injective g := by
    intro i j e
    exact T.equivFin.injective ((Fin.castLEEmb h).injective
      (congrArg Prod.snd (finProdFinEquiv.injective e)))
  let e := fun j => if j ∈ Set.range g then (1 : ℤ) else 0
  let u := Function.extend g (fun i : T => s i) (fun _ => l*n)
  refine ⟨e,u,fun j => ?_,?_⟩
  · constructor
    · unfold e; split <;> norm_num
    by_cases hj : j ∈ Set.range g
    · obtain ⟨i,rfl⟩ := hj
      unfold u
      rw [inject.extend_apply]
      have eq : s i / n = l := (mem_filter.mp i.property).2
      rw [← eq]
      exact Nat.div_mul_le_self _ _
    · exact le_of_eq (Function.extend_apply' (fun i : T => s i) (fun _ => l*n) j hj).symm
  rw [← sum_attach T]
  apply Fintype.sum_of_injective g inject
  · intro j hj; rw [show e j = 0 from ite_eq_right hj]; simp
  intro i
  have one : e (g i) = 1 := ite_eq_left (show g i ∈ Set.range g from Set.mem_range_self i)
  unfold u
  rw [inject.extend_apply,one]
  simp [g]

theorem factors (lemma21 : FactorLemma) : Factors := by
  intro b C hb hc
  let f (d : ℕ) := (d : ℚ)/b
  obtain ⟨D,hd,h⟩ := lemma21 b (C+1) ((range b).image f) hb (by omega)
  refine ⟨D*D,fun v n M hv hn hm blk => ?_⟩
  have bd : blocks (fun i => f (v i)) M n ≤ (C+1)*n := by
    rw [add_mul,one_mul]
    exact (recode_count v _ f (fun _ _ => rfl) M n).trans (Nat.add_le_add blk (by omega))
  obtain ⟨y,N,t,s,hy,hs,eq⟩ := h _ _ _ (fun i => mem_image.mpr ⟨v i,mem_range.mpr (hv i),rfl⟩)
    hn hm bd
  obtain ⟨L,hL⟩ := (Set.finite_range (fun i => s i / n)).bddAbove
  choose e u he pieceEq using fun l => window b n l y t s (hs l)
  let y' (j : Fin (D*D)) := y (finProdFinEquiv.symm j).1
  let e' (l : ℕ) (j : Fin (D*D)) := if l < L+1 then e l j else 0
  refine ⟨y',e',u,L+1,?_,?_,?_⟩
  · intro j
    have le := Nat.le_mul_of_pos_left D hd
    obtain ⟨hsize,m,hp,hm',z,hz⟩ := hy (finProdFinEquiv.symm j).1
    exact ⟨hsize.trans (by exact_mod_cast le),m,hp,hm'.trans (Nat.pow_le_pow_left le _),z,hz⟩
  · intro l j
    refine ⟨?_,(he l j).2,fun hl => ite_eq_right hl.not_gt⟩
    unfold e'; split
    · exact (he l j).1
    · simp
  have sub (i) (_ : i ∈ (univ : Finset (Fin N))) : s i / n ∈ range (L+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (hL (Set.mem_range_self i)))
  rw [← sum_fiberwise_of_maps_to sub] at eq
  calc
    _ = ∑ i ∈ range M, (f (v i) : ℝ) * ((b : ℝ)⁻¹)^i := by
      apply sum_congr rfl
      intro i _
      simp only [f,Rat.cast_div,Rat.cast_natCast,pow_succ]
      simp only [div_eq_mul_inv]
      ring
    _ = _ := eq.trans (sum_congr rfl fun l hl => by
      simpa only [piece,y',e',ite_eq_left (mem_range.mp hl)] using pieceEq l)
end CurveDigits
