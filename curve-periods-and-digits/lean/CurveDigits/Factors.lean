module
public import CurveDigits.Reader
@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter
open scoped Classical

/-- A padded version of the finite factorization. Duplicate each weight
as many times as the local multiplicity bound. In each length-n interval
a slot contains at most one start. Zero coefficients pad empty slots. -/
def piece (b : ℕ) {D : ℕ} (y : Fin D → ℝ) (e : ℕ → Fin D → ℤ) (s : ℕ → Fin D → ℕ)
    (l : ℕ) : ℝ := ∑ j, y j * (e l j * ((b : ℝ)⁻¹)^(s l j))

def Factors : Prop := ∀ (b C : ℕ), 2 ≤ b → 1 ≤ C → ∃ D : ℕ,
  ∀ (v : Word) (n M : ℕ), alphabet b v → 2 ≤ n → n ≤ M → blocks v M n ≤ C*n →
  ∃ (y : Fin D → ℝ) (e : ℕ → Fin D → ℤ) (s : ℕ → Fin D → ℕ) (N : ℕ),
    (∀ j, |y j| ≤ D ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ D^n ∧ ∃ t : ℤ, y j * m = t) ∧
    (∀ l j, |(e l j : ℝ)| ≤ 1 ∧ l*n ≤ s l j ∧ (N ≤ l → e l j = 0)) ∧
    value b v M = ∑ l ∈ range N, piece b y e s l

theorem finite_tail {a K : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hk : 0 ≤ K)
    (f : ℕ → ℝ) (h : ∀ l, |f l| ≤ K * a^l) (N L : ℕ) (hz : ∀ i, N ≤ i → f i = 0) :
    |(∑ l ∈ range N, f l) - ∑ l ∈ range L, f l| ≤ 2*K*a^L := by
  rcases le_total N L with hn|hn
  · have e : ∑ l ∈ range N, f l = ∑ l ∈ range L, f l :=
      sum_subset (range_mono hn) (fun i _ hi => hz i (by simpa using hi))
    rw [e,sub_self,abs_zero]
    positivity
  have step (n : ℕ) : |∑ i ∈ range n, f (L+i)| ≤ 2*K*a^L - 2*K*a^(L+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← add_assoc,pow_succ]
      refine (abs_add_le ..).trans ((add_le_add ih (h _)).trans ?_)
      nlinarith only [mul_le_mul_of_nonneg_left ha' (show 0 ≤ K*a^(L+n) by positivity)]
  have e := sum_range_add f L (N-L)
  rw [Nat.add_sub_of_le hn] at e
  rw [e,add_sub_cancel_left]
  exact (step _).trans (sub_le_self _ (by positivity))

theorem piece_tail {b D n : ℕ} (hb : 2 ≤ b) (hn : 2 ≤ n) {y : Fin D → ℝ}
    {e : ℕ → Fin D → ℤ} {s : ℕ → Fin D → ℕ} {N : ℕ}
    (hy : ∀ j, |y j| ≤ D)
    (he : ∀ l j, |(e l j : ℝ)| ≤ 1 ∧ l*n ≤ s l j ∧ (N ≤ l → e l j = 0)) (L : ℕ) :
    |(∑ l ∈ range N, piece b y e s l) - ∑ l ∈ range L, piece b y e s l| ≤
      2*((D : ℝ)*D)*((b : ℝ)⁻¹)^(L*n) := by
  rw [Nat.mul_comm L, pow_mul]
  apply finite_tail (by positivity) _ (by positivity)
  · intro l
    rw [← pow_mul,Nat.mul_comm n,mul_assoc]
    unfold piece
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _j : Fin D, D*((b : ℝ)⁻¹)^(l*n) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ ((b : ℝ)⁻¹)^(s l j) by positivity)]
        apply mul_le_mul (hy _) _ (by positivity) (by positivity)
        exact (mul_le_of_le_one_left (by positivity) (he l j).1).trans
          (pow_le_pow_of_le_one (invBase hb).1.le (invBase hb).2.le (he l j).2.1)
      _ = _ := by simp [nsmul_eq_mul]
  · intro i hi
    exact sum_eq_zero fun j _ => by rw [(he i j).2.2 hi]; simp
  · refine (pow_le_of_le_one (invBase hb).1.le (invBase hb).2.le (by omega : n ≠ 0)).trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hb : (2 : ℝ) ≤ b)

theorem compress {w : Frame} {B b C : ℕ} {n M : ℕ → ℕ} (r : Reader w B n)
    (factors : Factors) (hb : 2 ≤ b) (hB : b ≤ B) (hc : 1 ≤ C)
    (v : ℕ → Word) (hv : ∀ k, alphabet b (v k))
    (hn : ∀ k, 2 ≤ n k) (hM : ∀ k, n k ≤ M k)
    (h : ∀ k, blocks (v k) (M k) (n k) ≤ C*n k) :
    w.Good (r.read (fun k => value b (v k) (M k))) := by
  obtain ⟨D,hd⟩ := factors b C hb hc
  choose y e s N hy he eq using fun k => hd _ _ _ (hv k) (hn k) (hM k) (h k)
  let Y (j : Fin D) := r.read (fun k => y k j)
  let Z := univ.image Y
  let f (l : ℕ) (j : Fin D) (k : ℕ) := (e k l j : ℝ) * ((b : ℝ)⁻¹)^(s k l j)
  have by' (j : Fin D) : Bounded (fun k => y k j) := ⟨D,fun k => (hy k j).1⟩
  have be (l j) : Bounded (fun k => (e k l j : ℝ)) := ⟨1,fun k => (he k l j).1⟩
  have bf (l j) : Bounded (f l j) := (be l j).times ⟨1,fun k => by
    rw [abs_of_nonneg (by positivity)]
    exact powerBound hb _⟩
  have bp (l : ℕ) : Bounded (fun k => piece b (y k) (e k) (s k) l) :=
    Bounded.total univ (f := fun j k => y k j * f l j k) fun j _ => (by' j).times (bf l j)
  refine ⟨Z,?_,r.limit hb (boundedValue hb hv M) Z
    (fun L k => ∑ l ∈ range L, piece b (y k) (e k) (s k) l)
    (fun L => Bounded.total _ (f := fun l k => piece b (y k) (e k) (s k) l)
      (fun l _ => bp l)) ?_ ?_⟩
  · intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact r.rational _ (by' j) D fun k => (hy k j).2
  · intro L
    rw [r.total _ (f := fun l k => piece b (y k) (e k) (s k) l) (fun l _ => bp l)]
    apply Submodule.sum_mem
    intro l _
    unfold piece
    rw [r.total _ (f := fun j k => y k j * f l j k) (fun j _ => (by' j).times (bf l j))]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨q,g,hg⟩ := r.monomial b hb hB (fun k => s k l j) _ (be l j)
    rw [r.times _ _ (by' j) (bf l j),show r.read (f l j) = _ from hg, mul_smul_comm]
    exact (w.space _).smul_mem _ (w.atom (mem_image_of_mem Y (mem_univ j)) g)
  · intro L
    refine ⟨2*((D : ℝ)*D),Eventually.of_forall fun k => ?_⟩
    rw [eq k]
    exact piece_tail hb (hn k) (fun j => (hy k j).1) (he k) L
end CurveDigits
