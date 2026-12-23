module
public import EBlocks.Budget
public import EBlocks.Growth
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Real
open scoped Classical

variable {b a h P W B j k : ℕ} {S : Finset ℕ} {w : ℕ → ℕ}

theorem Den.mul {x y : ℝ} (hx : Den b a x) (hy : Den b h y) :
    Den b (a+h) (x*y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  refine ⟨m*n,?_⟩
  rw [pow_add,mul_mul_mul_comm,hm,hn,Int.cast_mul]

theorem Den.pow {x : ℝ} (hx : Den b a x) (j : ℕ) : Den b (a*j) (x^j) := by
  obtain ⟨m,hm⟩ := hx
  exact ⟨m^j,by rw [pow_mul,← mul_pow,hm,Int.cast_pow]⟩

theorem Den.prod {ι : Type} (I : Finset ι) (f : ι → ℝ) (d : ι → ℕ)
    (hf : ∀ i ∈ I, Den b h (f i)) (hj : ∑ i ∈ I, d i ≤ j) :
    Den b (h*j) (∏ i ∈ I, f i ^ d i) := by
  apply Den.pad _ (Nat.mul_le_mul_left h hj)
  clear hj
  induction I using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i I hi ih =>
    rw [prod_insert hi,sum_insert hi,Nat.mul_add]
    exact ((hf i (mem_insert_self _ _)).pow _).mul
      (ih (fun l hl => hf l (mem_insert_of_mem hl)))

/-- Clear denominators of every low-shift monomial simultaneously. -/
theorem common_denominator (hb : 2 ≤ b) (ha : 0 < a) (ht : Tiles P h S w)
    (v : Word) (d : List ℕ → ℕ) (r : ℕ → ℕ) {u : ℕ} (hu : u < B)
    (hj : ∑ i ∈ S.image (label v w), d i ≤ j)
    (hk : ∑ i ∈ S.image (fun x => x%a), r i ≤ k) :
    Den b (h*j+a*(k+B))
      ((∏ i ∈ S.image (label v w), wordValue b i ^ d i) *
       ((∏ i ∈ S.image (fun x => x%a), shift b i ^ r i) * shift b a ^ u)) := by
  rw [Nat.mul_add a]
  refine (Den.prod _ _ _ ?_ hj).mul ((Den.prod _ _ _ ?_ hk).mul
    (((shift_den hb le_rfl).pow u).pad (Nat.mul_le_mul_left a hu.le)))
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact word_den hb ht v hx
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact shift_den hb (Nat.mod_lt x ha).le

theorem unit_product {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (he : b ≤ 1) : a*b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans he

/-- Evaluate the product by a monomial t^u z, dropping exponents at least W. -/
def trunc (b a W u : ℕ) (v : Word) (S : Finset ℕ) (w : ℕ → ℕ) (z : ℝ) :=
  ∑ x ∈ S, if u+x/a < W then
    shift b a ^ (u+x/a) * shift b (x%a) * wordValue b (label v w x) * z else 0

theorem trunc_error (hb : 2 ≤ b) (ht : Tiles P h S w) (hW : P ≤ a*W)
    (ξ : ℝ) (u : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    |Int.fract ξ * (shift b a ^ u * z) - trunc b a W u (digit b ξ) S w z| ≤
      (S.card+1:ℝ)*exp (-(P*log (b : ℝ))) := by
  let v := digit b ξ
  let t := shift b a
  let f := products b a v S w
  let E := exp (-(P*log (b : ℝ)))
  have tt : 0 ≤ t ∧ t ≤ 1 := shift_unit hb _
  have ht' : |t^u*z| ≤ 1 := by
    rw [abs_mul,abs_pow,abs_of_nonneg tt.1]
    exact unit_product (pow_le_one₀ tt.1 tt.2) (abs_nonneg _) hz
  have hm : |Int.fract ξ * (t ^ u * z) - f * (t ^ u * z)| ≤ E := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht').trans (small_error hb ξ ht a)
  have he : |f * (t ^ u * z) - trunc b a W u v S w z| ≤ S.card*E := by
    unfold f products trunc
    rw [sum_mul,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x _
    split
    · rw [pow_add]
      unfold t
      rw [show shift b a ^ (x/a) * shift b (x%a) * wordValue b (label v w x) *
          (shift b a ^ u * z) - shift b a ^ u * shift b a ^ (x/a) * shift b (x%a) *
          wordValue b (label v w x) * z = 0 by ring,abs_zero]
      exact (exp_pos _).le
    · rename_i ge
      rw [sub_zero]
      change |t ^ (x/a) * _ * _ * (t ^ u * z)| ≤ E
      rw [show t ^ (x/a) * shift b (x%a) * wordValue b (label v w x) * (t^u*z) =
        t^(u+x/a) * (shift b (x%a) * wordValue b (label v w x) * z) by rw [pow_add]; ring,
        abs_mul,abs_pow,abs_of_nonneg tt.1]
      have hw := word_unit hb (valid hb ξ) w x
      have hs := shift_unit hb (x%a)
      apply le_trans (mul_le_of_le_one_right (pow_nonneg tt.1 _) ?_)
      · exact (pow_le_pow_of_le_one tt.1 tt.2 (le_of_not_gt ge)).trans (small_shift hb hW)
      rw [abs_mul,abs_of_nonneg (mul_nonneg hs.1 hw.1)]
      exact unit_product (unit_product hs.2 hw.1 hw.2) (abs_nonneg _) hz
  refine (abs_sub_le _ (f*(t^u*z)) _).trans ?_
  rw [add_mul,one_mul,add_comm (_ * E)]
  exact add_le_add hm he

end EBlocks
