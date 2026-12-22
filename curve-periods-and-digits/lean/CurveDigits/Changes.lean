module
public import CurveDigits.Reader
@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter
open scoped Classical

private theorem pad (b : ℕ) (v : ℕ → ℤ) (hv : ∀ i, |(v i : ℝ)| ≤ b) (J : Finset ℕ)
    (D : ℕ) (h : J.card ≤ D) : ∃ (e : ℕ → ℤ) (s : ℕ → ℕ), (∀ i, |(e i : ℝ)| ≤ b) ∧
      ∑ i ∈ J, (v i : ℝ) * ((b : ℝ)⁻¹)^(i+1) =
      ∑ i ∈ range D, (e i : ℝ) * ((b : ℝ)⁻¹)^(s i) := by
  induction J using Finset.induction_on generalizing D with
  | empty => exact ⟨fun _ => 0,fun _ => 0,by simp⟩
  | @insert a J ha ih =>
    rw [card_insert_of_notMem ha] at h
    cases D with
    | zero => omega
    | succ d =>
      obtain ⟨e,s,he,eq⟩ := ih d (by omega)
      refine ⟨fun i => if i = d then v a else e i, fun i => if i = d then a+1 else s i,?_,?_⟩
      · intro i; dsimp; split
        · exact hv a
        · exact he i
      rw [sum_insert ha,sum_range_succ,eq,add_comm]
      simp only [ite_true]
      congr 1
      exact sum_congr rfl fun i hi => by simp [(mem_range.mp hi).ne]

theorem middle {b : ℕ} {u v : Word} (hu : alphabet b u) (hv : alphabet b v) (n m D : ℕ)
    (hn : n ≤ m) (h : (errors u v n m).card ≤ D) :
    ∃ (e : ℕ → ℤ) (s : ℕ → ℕ), (∀ i, |(e i : ℝ)| ≤ b) ∧
      (value b u m - value b v m) - (value b u n - value b v n) =
      ∑ i ∈ range D, (e i : ℝ) * ((b : ℝ)⁻¹)^(s i) := by
  let a (i : ℕ) : ℤ := u i - (v i : ℤ)
  have ha (i : ℕ) : |(a i : ℝ)| ≤ b := by
    unfold a
    push_cast
    rw [abs_le]
    have h1 : (u i : ℝ) < b := by exact_mod_cast hu i
    have h2 : (v i : ℝ) < b := by exact_mod_cast hv i
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (u i), Nat.cast_nonneg (α := ℝ) (v i)]
  obtain ⟨e,s,he,eq⟩ := pad b a ha _ D h
  refine ⟨e,s,he,?_⟩
  rw [← eq, errors, sum_filter_of_ne (by intro i _ hi; by_contra he; exact hi (by simp [a,he]))]
  unfold value
  rw [← sum_range_add_sum_Ico _ hn, ← sum_range_add_sum_Ico (fun i =>
    (v i : ℝ) * ((b : ℝ)⁻¹)^(i+1)) hn]
  simp only [a,Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib]
  ring

def Many (n M : ℕ → ℕ) := ∀ L : ℕ, ∀ᶠ k in atTop, L * n k ≤ M k

def Sparse (u : Word) (v : ℕ → Word) (n : ℕ → ℕ) :=
  ∀ L : ℕ, 1 ≤ L → ∃ D : ℕ, ∀ᶠ k in atTop, (errors u (v k) (n k) (L*n k)).card ≤ D

theorem short {w : Frame} {B b : ℕ} {n : ℕ → ℕ} (r : Reader w B n)
    (hb : 2 ≤ b) (hB : b ≤ B) {u : Word} (hu : alphabet b u)
    {v : ℕ → Word} (hv : ∀ k, alphabet b (v k)) (sparse : Sparse u v n) (L : ℕ) :
    ∃ f : ℕ → ℝ, Bounded f ∧ r.read f ∈ w.space {1} ∧ ∀ᶠ k in atTop,
      (value b u ((L+1)*n k) - value b (v k) ((L+1)*n k)) -
      (value b u (n k) - value b (v k) (n k)) = f k := by
  obtain ⟨D,hD⟩ := sparse (L+1) (by omega)
  let P (k : ℕ) := (errors u (v k) (n k) ((L+1)*n k)).card ≤ D
  have aux (k : ℕ) : ∃ (e : ℕ → ℤ) (s : ℕ → ℕ), (∀ i, |(e i : ℝ)| ≤ b) ∧
      (P k → (value b u ((L+1)*n k) - value b (v k) ((L+1)*n k)) -
      (value b u (n k) - value b (v k) (n k)) =
      ∑ i ∈ range D, (e i : ℝ) * ((b : ℝ)⁻¹)^(s i)) := by
    by_cases p : P k
    · obtain ⟨e,s,he,h⟩ := middle hu (hv k) (n k) ((L+1)*n k) D
        (by rw [add_mul]; simp) p
      exact ⟨e,s,he,fun _ => h⟩
    exact ⟨fun _ => 0,fun _ => 0,by simp [p]⟩
  choose e s he eq using aux
  let f (i k : ℕ) := (e k i : ℝ) * ((b : ℝ)⁻¹)^(s k i)
  have be (i : ℕ) : Bounded (fun k => (e k i : ℝ)) := ⟨b,fun k => he k i⟩
  have bf (i : ℕ) : Bounded (f i) := (be i).times ⟨1,fun k => by
    rw [abs_of_nonneg (by positivity)]
    exact powerBound hb _⟩
  refine ⟨_,Bounded.total (range D) (f := f) (fun i _ => bf i),?_,hD.mono eq⟩
  rw [r.total _ (f := f) (fun i _ => bf i)]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨q,g,hg⟩ := r.monomial b hb hB (fun k => s k i) _ (be i)
  rw [show r.read (f i) = _ from hg]
  apply Submodule.smul_mem
  simpa using w.atom (mem_singleton_self (1 : w.Ω)) g
end CurveDigits
