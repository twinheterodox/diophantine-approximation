module
public import EBlocks.Fragments
@[expose] public section
noncomputable section
namespace EBlocks
open Finset
open scoped Classical
namespace Grid

variable {P L h n a J x : ℕ} {u : ℕ → ℕ} {α : Type} {v : ℕ → α}

def Copies (v : ℕ → α) (P L : ℕ) (u : ℕ → ℕ) :=
  ∀ x < P, src L u x ∈ marked v P L ∧ v (src L u x) = v x

/-- Copy a final short chunk from the suffix of the last full window. -/
theorem copies_exist (v : ℕ → α) (hL : 0 < L) (hp : L ≤ P) :
    ∃ u, Copies v P L u := by
  let offset := fun q => min (q*L) (P-L)
  choose i le fr eq using fun q => first_exists v L (offset q)
  refine ⟨fun q => i q + (q*L - offset q),?_⟩
  intro x hx
  let q := x / L
  have hx' : x%L + q*L = x := by rw [mul_comm]; exact Nat.mod_add_div x L
  have hk := Nat.mod_lt x hL
  have hi := le q
  have ht : offset q ≤ P-L := min_le_right _ _
  have hs : offset q ≤ q*L := min_le_left _ _
  have hr : x-offset q < L := by unfold offset; omega
  have he : src L (fun r => i r + (r*L - offset r)) x = i q + (x-offset q) := by
    change i q + (q*L - offset q) + x%L = _
    omega
  rw [he]
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),i q,by omega,fr q,by omega,by omega⟩,?_⟩
  have e := congrFun (eq q) (⟨x-offset q,hr⟩ : Fin L)
  simp only [window] at e
  rwa [Nat.add_sub_of_le (show offset q ≤ x by omega)] at e

def cells (P L h : ℕ) (u : ℕ → ℕ) :=
  (cuts P L h u).filter fun x => width P L h u x = h

theorem cell_count (hh : 0 < h) :
    (cells P L h u).card ≤ P / h := by
  suffices (cells P L h u).card ≤ (range P).card / h by simpa
  apply packing hh
  · intro x hx k hk
    have he := (mem_filter.mp hx).2
    unfold width at he
    exact mem_range.mpr (by omega)
  intro x hx y hy lt
  have ht := interior (mem_filter.mp hy).1 lt
  rwa [(mem_filter.mp hx).2] at ht

theorem cell_letter (hc : Copies v P L u) (hx : x ∈ cells P L h u) (k : ℕ) (hk : k < h) :
    src L u x + k ∈ marked v P L ∧ v (src L u x + k) = v (x+k) := by
  have he := (mem_filter.mp hx).2
  unfold width at he
  rw [← src_add u (by omega : x%L+k < L)]
  exact hc _ (by omega)

theorem source_count (hh : 0 < h) (hc : Copies v P L u) :
    ((cells P L h u).image (src L u)).card ≤ (marked v P L).card / h := by
  apply packing hh
  · intro z hz k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (cell_letter hc hx k hk).1
  intro x hx y hy lt
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have e : src L u i ≡ src L u j [MOD h] := by
    have ei := (mem_filter.mp hi).2
    have ej := (mem_filter.mp hj).2
    unfold width at ei ej
    change src L u i % h = src L u j % h
    omega
  have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) ((Nat.modEq_iff_dvd' lt.le).mp e)
  omega

theorem words_count (hh : 0 < h) (hc : Copies v P L u) :
    ((cells P L h u).image (label v (width P L h u))).card ≤ (marked v P L).card / h := by
  refine le_trans (compressed _ _ (src L u) ?_) (source_count hh hc)
  intro x hx y hy e
  unfold label
  rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2]
  congr 1
  funext i
  unfold window
  rw [← (cell_letter hc hx _ i.isLt).2,← (cell_letter hc hy _ i.isLt).2,e]

end Grid

open Grid

/-- Copy lemma. Taking J = ceil(P/L) realizes the manuscript's bounds.
All quotients are natural-number floors. -/
theorem copy {α : Type} {v : ℕ → α} {P L n a h J : ℕ}
    (hL : 1 ≤ L) (hn : 2*L ≤ n+1)
    (hr : ∃ s, s+n ≤ P ∧ ¬ Fresh v n s)
    (hh : 0 < h) (ha : a ∣ h) (hJ : P ≤ J*L) :
    ∃ S w, Tiles P h S w ∧
      (S.image (label v w)).card ≤ (blocks v P n + 2*(L-1))/h + 2*J ∧
      S.card ≤ P/h + 2*J ∧
      (S.image (fun x => x%a)).card ≤ 2*J := by
  have hp : L ≤ P := by obtain ⟨s,hs,_⟩ := hr; omega
  obtain ⟨u,hc⟩ := copies_exist v hL hp
  let S := cuts P L h u
  let w := width P L h u
  let F := S.filter fun x => w x ≠ h
  let T := cells P L h u
  have hf : F.card ≤ 2*J := fragments hL hJ
  refine ⟨S,w,tiles P u hL hh,?_,?_,remainders hL hJ ha⟩
  · have eq : S = T ∪ F := (filter_union_filter_not_eq (fun x => w x = h) S).symm
    have hw := words_count hh hc
    have hm := first_bounds hL hn hr
    rw [eq,image_union]
    exact le_trans (card_union_le _ _) (Nat.add_le_add
      (hw.trans (Nat.div_le_div_right hm)) (card_image_le.trans hf))
  · have eq : T.card + F.card = S.card := card_filter_add_card_filter_not (fun x => w x = h)
    rw [← eq]
    exact Nat.add_le_add (cell_count hh) hf

end EBlocks
