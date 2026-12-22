module
public import CurveDigits.Changes
public import CurveDigits.Factors
@[expose] public section
noncomputable section
namespace CurveDigits
open Finset Filter
open scoped Classical
variable {w : Frame} {B b : ℕ} {n M : ℕ → ℕ}

theorem Bounded.minus {a b} (ha : Bounded a) (hb : Bounded b) :
    Bounded (fun k => a k - b k) := by
  obtain ⟨A,h⟩ := hb
  simp_rw [sub_eq_add_neg]
  exact ha.plus ⟨A,by simpa⟩

theorem correction (r : Reader w B n) (hb : 2 ≤ b) (hB : b ≤ B) (many : Many n M)
    {u : Word} (hu : alphabet b u) {v : ℕ → Word} (hv : ∀ k, alphabet b (v k))
    (sp : Sparse u v n) (simple : w.Good (r.read (fun k => value b (v k) (M k)))) :
    w.Good (r.read (fun k => value b u (M k))) := by
  let A (m : ℕ → ℕ) (k : ℕ) := value b u (m k)
  let V (m : ℕ → ℕ) (k : ℕ) := value b (v k) (m k)
  have ba (m) : Bounded (A m) := boundedValue hb (fun _ => hu) m
  have bv (m) : Bounded (V m) := boundedValue hb hv m
  let f (k : ℕ) := (A M k - V M k) - (A n k - V n k)
  have bf : Bounded f := ((ba M).minus (bv M)).minus ((ba n).minus (bv n))
  choose a ha hm he using short r hb hB hu hv sp
  have approx : r.read f ∈ w.approx {1} := by
    apply r.limit hb bf {1} a ha hm
    intro L
    refine ⟨2,?_⟩
    filter_upwards [many (L+1),he L] with k hk h
    unfold f A V
    rw [← h]
    let t := (L+1)*n k
    have e : ((b : ℝ)⁻¹)^t ≤ ((b : ℝ)⁻¹)^(L*n k) :=
      pow_le_pow_of_le_one (invBase hb).1.le (invBase hb).2.le (by unfold t; gcongr; omega)
    have a1 := abs_le.mp ((value_tail hb hu hk).trans e)
    have a2 := abs_le.mp ((value_tail hb (hv k) hk).trans e)
    rw [abs_le]
    constructor <;> linarith
  have good : w.Good (r.read f) :=
    ⟨{1},by simp,approx⟩
  have hA := r.rational (A n) (ba n) b (fun k => ⟨b^(n k),Nat.one_le_pow _ _ (by omega),le_rfl,
    value_code b hb u (n k) |>.imp fun t ht => by simpa [A] using ht⟩)
  have hV := r.rational (V n) (bv n) b (fun k => ⟨b^(n k),Nat.one_le_pow _ _ (by omega),le_rfl,
    value_code b hb (v k) (n k) |>.imp fun t ht => by simpa [V] using ht⟩)
  have eq : r.read (A M) = r.read f + (r.read (A n) - r.read (V n)) + r.read (V M) := by
    unfold f
    rw [r.sub ((ba M).minus (bv M)) ((ba n).minus (bv n)),r.sub (ba M) (bv M),
      r.sub (ba n) (bv n),sub_add_cancel,sub_add_cancel]
  change w.Good (r.read (A M))
  rw [eq]
  exact .add _ (.add _ good (.weight _ (w.L.sub_mem hA hV))) simple

theorem realize (r : Reader w B n) (factors : Factors) (x : ℝ) (hb : 2 ≤ b) (hB : b ≤ B)
    (many : Many n M) (hn : ∀ k, 2 ≤ n k) (hM : ∀ k, n k ≤ M k)
    (C : ℕ) (hc : 1 ≤ C) (v : ℕ → Word) (hv : ∀ k, alphabet b (v k))
    (h : ∀ k, blocks (v k) (M k) (n k) ≤ C*n k) (sp : Sparse (digit b x) v n) :
    w.Good (w.c x) := by
  have g := correction r hb hB many (valid hb x) hv sp (compress r factors hb hB hc v hv hn hM h)
  have hu := boundedValue hb (v := fun _ => digit b x) (fun _ => valid hb x) M
  have hc' : Bounded (fun _ => Int.fract x) := ⟨_,fun _ => le_rfl⟩
  have e := r.vanish hb (hu.minus hc') (fun L => ⟨1, by
    filter_upwards [many L] with k hk
    rw [one_mul]
    exact (digits_tail hb x _).trans
      (pow_le_pow_of_le_one (invBase hb).1.le (invBase hb).2.le hk)⟩)
  rw [r.sub hu hc',r.constant,sub_eq_zero] at e
  rw [e] at g
  have hfloor : w.c ((⌊x⌋ : ℤ) : ℂ) ∈ w.L := by simp
  have eq : w.c (x : ℂ) = w.c (Int.fract x : ℝ) + w.c ((⌊x⌋ : ℤ) : ℂ) := by
    rw [← map_add, ← Complex.ofReal_intCast, ← Complex.ofReal_add,Int.fract_add_floor]
  rw [eq]
  exact .add _ g (.weight _ hfloor)
end CurveDigits
