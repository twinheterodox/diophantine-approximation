module
public import CurveDigits.Digits
public import CurveDigits.Fields
@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter CurveDigits.Frame
open scoped Classical

def Bounded (x : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ k, |x k| ≤ C

theorem Bounded.plus {a b} (ha : Bounded a) (hb : Bounded b) :
    Bounded (fun k => a k + b k) := by
  obtain ⟨A,ha⟩ := ha
  obtain ⟨B,hb⟩ := hb
  exact ⟨A+B,fun k => (abs_add_le ..).trans (add_le_add (ha k) (hb k))⟩

theorem Bounded.times {a b} (ha : Bounded a) (hb : Bounded b) :
    Bounded (fun k => a k * b k) := by
  obtain ⟨A,ha⟩ := ha
  obtain ⟨B,hb⟩ := hb
  exact ⟨A*B,fun k => by
    rw [abs_mul]
    exact mul_le_mul (ha k) (hb k)
      (abs_nonneg _) ((abs_nonneg _).trans (ha k))⟩

theorem Bounded.total {ι : Type} (s : Finset ι) {f : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, Bounded (f i)) : Bounded (fun k => ∑ i ∈ s, f i k) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (by simp)).plus (ih fun i hi => h i (by simp [hi]))

theorem invBase {b : ℕ} (hb : 2 ≤ b) : (0 : ℝ) < (b : ℝ)⁻¹ ∧ (b : ℝ)⁻¹ < 1 :=
  ⟨by positivity, inv_lt_one_of_one_lt₀ (by exact_mod_cast hb : (1 : ℝ) < b)⟩

theorem powerBound {b : ℕ} (hb : 2 ≤ b) (i : ℕ) : ((b : ℝ)⁻¹)^i ≤ 1 :=
  pow_le_one₀ (invBase hb).1.le (invBase hb).2.le

theorem boundedValue {b : ℕ} (hb : 2 ≤ b) {v : ℕ → Word} (hv : ∀ k, alphabet b (v k))
    (m : ℕ → ℕ) : Bounded (fun k => value b (v k) (m k)) :=
  ⟨1,fun k => by
    obtain ⟨h,h'⟩ := value_bounds hb (hv k) (m k)
    rw [abs_of_nonneg h]
    exact h'.trans (sub_le_self _ (by positivity))⟩

/-- Restriction of the quotient map of Chen §4.1 to bounded real sequences.
The bound B restricts the primes to those occurring in the bases 2,...,B.
The last clause is a single monomial, with zero allowed when its degree
escapes to infinity. -/
structure Reader (w : Frame) (B : ℕ) (n : ℕ → ℕ) where
  read : (ℕ → ℝ) → w.Ω
  constant : ∀ x : ℝ, read (fun _ => x) = w.c x
  plus : ∀ f g, Bounded f → Bounded g → read (fun k => f k + g k) = read f + read g
  times : ∀ f g, Bounded f → Bounded g → read (fun k => f k * g k) = read f * read g
  small : ∀ (f : ℕ → ℝ), Bounded f → ∀ (b L : ℕ) (C : ℝ), 2 ≤ b →
    (∀ᶠ k in atTop, |f k| ≤ C * ((b : ℝ)⁻¹)^(L*n k)) → ‖read f‖ ≤ ((b : ℝ)⁻¹)^L
  rational : ∀ f, Bounded f → ∀ D : ℕ, (∀ k, ∃ m : ℕ, 1 ≤ m ∧ m ≤ D^(n k) ∧
    ∃ t : ℤ, f k * m = t) → read f ∈ w.L
  monomial : ∀ (b : ℕ), 2 ≤ b → b ≤ B → ∀ (s : ℕ → ℕ) (e : ℕ → ℤ),
    Bounded (fun k => (e k : ℝ)) → ∃ (q : ℚ) (g : w.G),
      read (fun k => (e k : ℝ) * ((b : ℝ)⁻¹)^(s k)) = q • w.u g

def Arithmetic (F : Periods) : Prop :=
  ∀ (B : ℕ) (n : ℕ → ℕ), Tendsto n atTop atTop →
    ∃ w : Frame, w.Subspace F ∧ Nonempty (Reader w B n)

namespace Reader
variable {w : Frame} {B : ℕ} {n : ℕ → ℕ} (r : Reader w B n)
theorem zero : r.read (fun _ => 0) = 0 := by simpa using r.constant 0

theorem total {ι : Type} (s : Finset ι) {f : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, Bounded (f i)) :
    r.read (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, r.read (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using r.zero
  | @insert a s ha ih =>
    have h' : ∀ i ∈ s, Bounded (f i) := fun i hi => h i (by simp [hi])
    simp only [sum_insert ha, r.plus _ _ (h a (by simp)) (Bounded.total s h'),ih h']

theorem sub {a b} (ha : Bounded a) (hb : Bounded b) :
    r.read (fun k => a k - b k) = r.read a - r.read b := by
  have hh : Bounded (fun k => a k - b k) := by
    obtain ⟨A,h⟩ := hb
    simp_rw [sub_eq_add_neg]
    exact ha.plus ⟨A,by simpa⟩
  have h := r.plus _ _ hh hb
  simp only [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem limit {b : ℕ} (hb : 2 ≤ b) {f} (hf : Bounded f)
    (Z : Finset w.Ω) (a : ℕ → ℕ → ℝ) (ha : ∀ L, Bounded (a L))
    (mem : ∀ L, r.read (a L) ∈ w.space Z)
    (tail : ∀ L, ∃ C, ∀ᶠ k in atTop, |f k - a L k| ≤ C * ((b : ℝ)⁻¹)^(L*n k)) :
    r.read f ∈ w.approx Z := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨L,hL⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (invBase hb).1.le
    (invBase hb).2).eventually (gt_mem_nhds he)).exists
  obtain ⟨C,hC⟩ := tail L
  refine ⟨_,mem L,?_⟩
  rw [dist_eq_norm, ← r.sub hf (ha L)]
  refine lt_of_le_of_lt (r.small _ ?_ b L C hb hC) hL
  obtain ⟨A,h⟩ := ha L
  simp_rw [sub_eq_add_neg]
  exact hf.plus ⟨A,by simpa⟩

theorem vanish {b : ℕ} (hb : 2 ≤ b) {f} (hf : Bounded f)
    (tail : ∀ L, ∃ C, ∀ᶠ k in atTop, |f k| ≤ C * ((b : ℝ)⁻¹)^(L*n k)) :
    r.read f = 0 := by
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (invBase hb).1.le (invBase hb).2)
  exact Eventually.of_forall fun L => by
    obtain ⟨C,h⟩ := tail L
    exact r.small _ hf b L C hb h
end Reader
end CurveDigits
