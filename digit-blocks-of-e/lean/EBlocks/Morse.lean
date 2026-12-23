module
public import EBlocks.Starts
public import EBlocks.Lindemann
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.RingTheory.Localization.Integral
@[expose] public section
noncomputable section
namespace EBlocks
open Finset
open scoped Classical

theorem e_transcendental : Transcendental ℚ (Real.exp 1) := by
  apply mt (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr
  intro h
  apply Complex.transcendental_e
  simpa only [Complex.coe_algebraMap,Complex.ofReal_exp,Complex.ofReal_one] using
    h.algebraMap (A := ℂ)

theorem fract_e : Int.fract (Real.exp 1) = Real.exp 1 - 2 := by
  have h : ⌊Real.exp 1⌋ = 2 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨Real.exp_one_gt_two.le,by linarith [Real.exp_one_lt_three]⟩
  simp [Int.fract,h]

theorem tail_injective {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : Irrational x)
    {i j : ℕ} (h : ∀ k, digit b x (i+k) = digit b x (j+k)) : i = j := by
  let r := fun a => Int.fract x * (b : ℝ)^a - code b x a
  have rem (a : ℕ) : 0 ≤ r a ∧ r a < 1 := by
    unfold r code
    exact ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Int.fract_nonneg x) (by positivity))),
      sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩
  have step (a : ℕ) : r (a+1) = r a * b - digit b x a := by
    unfold r digit
    rw [Nat.cast_sub (code_step hb x a).1,Nat.cast_mul,pow_succ]
    ring
  have iter (k : ℕ) : r (i+k) - r (j+k) = (r i - r j) * (b : ℝ)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc,step,step,h k,sub_sub_sub_cancel_right,
        ← sub_mul,ih,pow_succ,mul_assoc]
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have eq : r i = r j := by
    by_contra hn
    have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/|r i-r j|) hb'
    have hlt : |r (i+k)-r (j+k)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [(rem (i+k)).1,(rem (i+k)).2,(rem (j+k)).1,(rem (j+k)).2]
    rw [iter,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b : ℝ)^k)] at hlt
    linarith [(div_lt_iff₀ hp).mp hk]
  by_contra hne
  have diff : (b : ℤ)^i - (b : ℤ)^j ≠ 0 :=
    sub_ne_zero.mpr fun e => hne ((pow_right_strictMono₀ (by exact_mod_cast hb : (1 : ℤ) < b)).injective e)
  have hi : Irrational (Int.fract x) := hx.sub_intCast _
  apply (hi.mul_intCast diff).ne_int ((code b x i : ℤ) - code b x j)
  push_cast
  unfold r at eq
  linarith

theorem fresh_count {α : Type} (v : ℕ → α) (n : ℕ)
    (hf : (Set.range (window v n)).Finite) :
    {i | Fresh v n i}.Finite ∧
    (Set.range (window v n)).ncard = {i | Fresh v n i}.ncard := by
  let S := {i | Fresh v n i}
  have inj : Set.InjOn (window v n) S := fun _ ha _ hb e => Fresh.eq ha hb e
  have fin : S.Finite := hf.of_injOn (fun a _ => Set.mem_range_self a) inj
  have im : Set.range (window v n) = window v n '' S := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
    rintro _ ⟨a,rfl⟩
    obtain ⟨i,_,hi,e⟩ := first_exists v n a
    exact ⟨i,hi,e⟩
  exact ⟨fin, im ▸ (Set.ncard_image_iff fin).mpr inj⟩

/-- At a plateau, the first representative of a block also represents
its extension. Thus equal windows give equal infinite tails. -/
theorem deterministic {α : Type} {v : ℕ → α} {n : ℕ}
    (h : ∀ i, Fresh v (n+1) i → Fresh v n i)
    {a b : ℕ} (e : window v n a = window v n b) (k : ℕ) : v (a+k) = v (b+k) := by
  have extend (i j) (hij : window v n i = window v n j) :
      window v (n+1) i = window v (n+1) j := by
    obtain ⟨u,_,hu,eu⟩ := first_exists v (n+1) i
    obtain ⟨w,_,hw,ew⟩ := first_exists v (n+1) j
    have same : u = w := by
      apply (h u hu).eq (h w hw)
      funext l
      exact (congrFun eu l.castSucc).trans ((congrFun hij l).trans (congrFun ew l.castSucc).symm)
    exact eu.symm.trans (same ▸ ew)
  have every (l : ℕ) : window v n (a+l) = window v n (b+l) := by
    induction l with
    | zero => exact e
    | succ l ih =>
      funext z
      have ht := congrFun (extend _ _ ih) z.succ
      simp only [window,Fin.val_succ] at ht ⊢
      convert ht using 2 <;> omega
  simpa only [window,Fin.val_zero,Nat.add_zero] using congrFun (extend _ _ (every k)) 0

theorem morse_hedlund {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : Irrational x) (n : ℕ) :
    n < complexity b x n := by
  let v := digit b x
  induction n with
  | zero => exact (Set.ncard_pos (finite_windows hb x 0)).mpr (Set.range_nonempty _)
  | succ n ih =>
    obtain ⟨fin,eq⟩ := fresh_count v n (finite_windows hb x n)
    obtain ⟨fin',eq'⟩ := fresh_count v (n+1) (finite_windows hb x (n+1))
    have ss : {i | Fresh v n i} ⊂ {i | Fresh v (n+1) i} := by
      refine ⟨fun i hi => Fresh.enlarge hi le_rfl (by omega),?_⟩
      intro h
      obtain ⟨i,hi⟩ := fin.exists_notMem
      obtain ⟨j,hji,hj,e⟩ := first_exists v n i
      have he := tail_injective hb hx (deterministic (v := v) (n := n) (fun _ => @h _) e)
      exact hi (he ▸ hj : Fresh v n i)
    have lt : complexity b x n < complexity b x (n+1) := by
      change (Set.range (window v n)).ncard < (Set.range (window v (n+1))).ncard
      rw [eq,eq']
      exact Set.ncard_lt_ncard ss fin'
    omega

end EBlocks
