module
public import CurveDigits.Lift
@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter IntermediateField CurveDigits.Frame
open scoped Classical Topology

def Independent {ι : Type} [Fintype ι] (r : ι → ℚ) : Prop :=
  ∀ e : ι → ℤ, (∏ i, r i ^ e i) = 1 → ∀ i, e i = 0

/-- Chen, Theorem 3, at the real place of the rationals. -/
def IndependentSeries : Prop :=
  ∀ (ι : Type) [Fintype ι] (r : ι → ℚ) (a : ι → ℕ → ℚ) (x : ι → ℝ),
    Independent r → (∀ i, r i ≠ 0 ∧ |(r i : ℝ)| < 1) →
    (∀ i, (Set.range (a i)).Finite) →
    (∀ i, ∃ C : ℕ, ∀ M n, 1 ≤ n → blocks (a i) M n ≤ C*n) →
    (∀ i, Tendsto (fun m : ℕ => ∑ j ∈ range m, (a i j : ℝ) * (r i : ℝ)^j)
      atTop (𝓝 (x i))) →
    (∀ i, Transcendental ℚ (x i : ℂ)) → AlgebraicIndependent ℚ (fun i => (x i : ℂ))

theorem recode_count {α β : Type} (u : ℕ → α) (v : ℕ → β) (f : α → β)
    (h : ∀ i, i ≠ 0 → v i = f (u i)) (M n : ℕ) : blocks v M n ≤ blocks u M n + 1 := by
  let T := (range (M+1-n)).image (fun a (i : Fin n) => u (a+i.val))
  let g (w : Fin n → α) (i : Fin n) := f (w i)
  let z (i : Fin n) := v (0+i.val)
  refine le_trans (card_le_card ?_) ((card_insert_le z (T.image g)).trans
    (Nat.add_le_add_right card_image_le 1))
  intro w hw
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
  by_cases e : a = 0
  · subst a; exact mem_insert_self ..
  apply mem_insert_of_mem
  refine mem_image.mpr ⟨_,mem_image.mpr ⟨a,ha,rfl⟩,?_⟩
  exact funext fun i => (h (a+i.val) (by omega)).symm

/-- Absorb the integer part in the zeroth coefficient. -/
def coefficients (b : ℕ) (x : ℝ) (j : ℕ) : ℚ :=
  digit b x j / (b : ℚ) + if j = 0 then (⌊x⌋ : ℚ) else 0

theorem finite_alphabet {b : ℕ} (hb : 2 ≤ b) (x : ℝ) : (Set.range (coefficients b x)).Finite := by
  apply Set.Finite.subset (((Set.finite_Iio b).image (fun d : ℕ => (d : ℚ)/b)).insert
    (coefficients b x 0))
  rintro _ ⟨j,rfl⟩
  by_cases hj : j = 0
  · simp [hj]
  exact Set.mem_insert_of_mem _ ⟨digit b x j,valid hb x j,by simp [coefficients,hj]⟩

theorem series_count {b : ℕ} {x : ℝ} (h : LinearWord b x) :
    ∃ C : ℕ, ∀ M n, 1 ≤ n → blocks (coefficients b x) M n ≤ C*n := by
  obtain ⟨C,_,h⟩ := h
  refine ⟨C+1,fun M n hn => ?_⟩
  have c := recode_count (digit b x) (coefficients b x) (fun d => (d : ℚ)/b)
    (fun j hj => by simp [coefficients,hj]) M n
  rw [add_mul,one_mul]
  exact c.trans (Nat.add_le_add (h M n hn) hn)

theorem series_limit {b : ℕ} (hb : 2 ≤ b) (x : ℝ) :
    Tendsto (fun m : ℕ => ∑ j ∈ range m, (coefficients b x j : ℝ) * (((b : ℚ)⁻¹ : ℚ) : ℝ)^j)
      atTop (𝓝 x) := by
  have tv : Tendsto (value b (digit b x)) atTop (𝓝 (Int.fract x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (invBase hb).1.le (invBase hb).2)
      (fun _ => norm_nonneg _) (fun m => by simpa only [Real.norm_eq_abs] using digits_tail hb x m)
  have t := tv.add_const (⌊x⌋ : ℝ)
  rw [Int.fract_add_floor] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [coefficients,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_inv,
    apply_ite Rat.cast,Rat.cast_intCast,Rat.cast_zero,add_mul,sum_add_distrib,
    ite_mul,zero_mul,sum_ite_eq',mem_range,ite_eq_left hm,pow_zero,mul_one]
  unfold value
  congr 1
  exact sum_congr rfl fun j _ => by rw [pow_succ,div_eq_mul_inv]; ring
end CurveDigits
