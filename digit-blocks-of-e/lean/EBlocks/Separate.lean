module
public import EBlocks.Saturate
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
variable {ι : Type} {M : ℕ} {a : ι → ℕ} {k : ℕ}
  {x : Fin M × ι → ℚ} {R : Submodule ℚ (ι → ℚ)}

def shifted (a : ι → ℕ) (l : ℕ) (x : Fin M × ι → ℚ) :=
  stepQ M a x + (l:ℚ) • x

def rowAt (x : Fin M × ι → ℚ) (q : Fin M) : ι → ℚ := fun i => x (q,i)

theorem shift_block (a : ι → ℕ) (k l : ℕ) (x : Fin M × ι → ℚ) (q : Fin M) :
    blockMap a k (rowAt (shifted a l x) q) =
    (if h : q.val+1 < M then blockMap a k (rowAt x ⟨q.val+1,h⟩) else 0) +
    ((l:ℚ) - k) • blockMap a k (rowAt x q) := by
  ext i
  by_cases hk : a i = k <;> by_cases hq : q.val+1 < M <;>
    simp [blockMap,rowAt,shifted,stepQ,hk,hq] <;> ring

theorem unshift {l : ℕ} (hl : l ≠ k)
    (hx : ∀ q, blockMap a k (rowAt (shifted a l x) q) ∈ R) :
    ∀ q, blockMap a k (rowAt x q) ∈ R := by
  have hz : (l:ℚ)-k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl)
  intro q
  suffices ∀ n, ∀ i : Fin M, M ≤ i.val+n → blockMap a k (rowAt x i) ∈ R from
    this M q (by omega)
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    have hh := hx i
    rw [shift_block] at hh
    apply (R.smul_mem_iff hz).mp
    by_cases h : i.val+1 < M
    · rw [dite_eq_left h] at hh
      exact (R.add_mem_iff_right (ih ⟨i.val+1,h⟩ (by simp; omega))).mp hh
    · simpa [h] using hh

theorem shift_other (l : ℕ) (s : Finset ℕ)
    (hx : ∀ (i : ι), a i ≠ k → a i ∉ s → ∀ q, x (q,i) = 0) :
    ∀ (i : ι), a i ≠ k → a i ∉ s → ∀ q, shifted a l x (q,i) = 0 := by
  intro i hi hj q
  simp [shifted,stepQ,hx i hi hj]

theorem isolate [Fintype ι] (a : ι → ℕ) (k : ℕ) (Y : (Fin M × ι → ℚ) → Prop)
    (hy : ∀ y, Y y → ∀ l, Y (shifted a l y))
    (hp : ∀ y, Y y → (∀ i, a i ≠ k → ∀ q, y (q,i) = 0) →
      ∀ q, blockMap a k (rowAt y q) ∈ R) (hx : Y x) :
    ∀ q, blockMap a k (rowAt x q) ∈ R := by
  suffices ∀ s : Finset ℕ, k ∉ s → ∀ y, Y y →
      (∀ i, a i ≠ k → a i ∉ s → ∀ q, y (q,i) = 0) →
      ∀ q, blockMap a k (rowAt y q) ∈ R by
    refine this ((univ.image a).erase k) (notMem_erase _ _) x hx ?_
    exact fun i hi hj => False.elim (hj (mem_erase.mpr ⟨hi,mem_image_of_mem a (mem_univ i)⟩))
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ y h h' => hp y h fun i hi => h' i hi (notMem_empty _)
  | @insert l s _ ih =>
    intro hl y hyv hs
    have hne : l ≠ k := fun e => hl (e ▸ mem_insert_self _ _)
    have hk : k ∉ s := fun h => hl (mem_insert_of_mem h)
    suffices ∀ n, ∀ z, Y z → (∀ i, a i ≠ k → a i ∉ insert l s → ∀ q, z (q,i) = 0) →
        (∀ i, a i = l → ∀ q : Fin M, n ≤ q.val → z (q,i) = 0) →
        ∀ q, blockMap a k (rowAt z q) ∈ R from this M y hyv hs (by intros; omega)
    intro n
    induction n with
    | zero =>
      intro z hz h' ht
      apply ih hk z hz
      intro i hi hj
      by_cases he : a i = l
      · exact fun q => ht i he q (Nat.zero_le _)
      · exact h' i hi (by simp [he,hj])
    | succ n hn =>
      intro z hz h' ht
      apply unshift hne
      apply hn _ (hy z hz l) (shift_other _ _ h')
      intro i hi q hq
      simp [shifted,stepQ,hi]
      exact fun h => ht i hi ⟨_,h⟩ (by simp; omega)

end EBlocks
