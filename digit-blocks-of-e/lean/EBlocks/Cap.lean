module
public import EBlocks.Greedy
@[expose] public section
noncomputable section
namespace EBlocks
open Finset Module
open scoped Classical

variable {α ι V : Type} [Fintype ι] [LinearOrder α] [AddCommGroup V] [Module ℚ V]
  [FiniteDimensional ℚ V]

def degree (a : ι → α → ℕ) (x : α) := ∑ i, a i x

theorem charge {a : ι → α → ℕ} {U T : Finset α} (p : ι → α → α)
    (down : ∀ i, ∀ x ∈ U, 0 < a i x → p i x ∈ T ∧ a i x = a i (p i x)+1)
    (inj : ∀ i, ∀ x ∈ U, 0 < a i x → ∀ y ∈ U, 0 < a i y → p i x = p i y → x = y) :
    (∑ x ∈ U, degree a x) ≤ (∑ x ∈ T, degree a x) + Fintype.card ι * T.card := by
  have step (i : ι) : (∑ x ∈ U, a i x) ≤ ∑ y ∈ T, (a i y+1) := by
    let A := U.filter fun x => 0 < a i x
    have hi : Set.InjOn (p i) (A : Set α) := fun x hx y hy =>
      inj i x (mem_filter.mp hx).1 (mem_filter.mp hx).2 y (mem_filter.mp hy).1 (mem_filter.mp hy).2
    have hs : A.image (p i) ⊆ T := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (down i x (mem_filter.mp hx).1 (mem_filter.mp hx).2).1
    calc
      _ = ∑ x ∈ A, a i x := by
        symm
        exact sum_subset (filter_subset _ _) (fun x hx he => by
          by_contra! h
          exact he (mem_filter.mpr ⟨hx,Nat.pos_of_ne_zero h⟩))
      _ = ∑ y ∈ A.image (p i), (a i y+1) := by
        rw [sum_image hi]
        exact sum_congr rfl (fun x hx => (down i x (mem_filter.mp hx).1 (mem_filter.mp hx).2).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (by intros; omega)
  have h := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_comm,sum_comm (s := univ) (t := T)] at h
  simpa [degree,sum_add_distrib,mul_comm] using h

/-- A one-degree reduction, derived by transporting earlier dependencies.
The size of the other label sets plays no role. -/
theorem lower_cap (v : α → V) (S : Finset α) (a : ι → α → ℕ) (j : ℕ)
    (p : ι → α → α) (mul : ι → V →ₗ[ℚ] V)
    (cap : ∀ x ∈ S, degree a x ≤ j)
    (down : ∀ i, ∀ x ∈ S, 0 < a i x → p i x ∈ S ∧ degree a (p i x) < j ∧
      a i x = a i (p i x)+1 ∧ mul i (v (p i x)) = v x ∧
      ∀ z ∈ earlier S (p i x), ∃ t ∈ earlier S x, mul i (v z) = v t)
    (inj : ∀ i, ∀ x ∈ S, 0 < a i x → ∀ y ∈ S, 0 < a i y → p i x = p i y → x = y) :
    j * finrank ℚ (space v S) ≤ (j + Fintype.card ι) *
      finrank ℚ (space v (S.filter (fun x => degree a x < j))) := by
  let U := kept v S
  let T := U.filter fun x => degree a x < j
  let H := U.filter fun x => ¬degree a x < j
  have hU : U ⊆ S := filter_subset _ _
  have hs : T ⊆ kept v (S.filter (fun x => degree a x < j)) := by
    intro x hx
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    exact kept_subset v (filter_subset _ _) hx (mem_filter.mpr ⟨hU hx,hl⟩)
  have h : (∑ x ∈ U, degree a x) ≤ (∑ x ∈ T, degree a x) + Fintype.card ι * T.card := by
    refine charge p ?_ ?_
    · intro i x hx hp
      obtain ⟨ht,hd,hw,he,hf⟩ := down i x (hU hx) hp
      exact ⟨mem_filter.mpr ⟨predecessor hx ht (mul i) he hf,hd⟩,hw⟩
    · exact fun i x hx hpx y hy hpy => inj i x (hU hx) hpx y (hU hy) hpy
  have htop : (∑ x ∈ H, degree a x) = H.card * j := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx => le_antisymm (cap x (hU (mem_filter.mp hx).1))
      (Nat.le_of_not_lt (mem_filter.mp hx).2)
  have hcard : T.card + H.card = U.card := card_filter_add_card_filter_not _
  have heq : (∑ x ∈ T, degree a x) + (∑ x ∈ H, degree a x) = ∑ x ∈ U, degree a x :=
    sum_filter_add_sum_filter_not _ _ _
  rw [← kept_card,← kept_card]
  apply le_trans _ (Nat.mul_le_mul_left _ (card_le_card hs))
  change j*U.card ≤ _
  rw [← hcard,Nat.mul_add,Nat.add_mul,mul_comm j H.card]
  omega

/-- Telescoping with the elementary linear lower bound avoids factorials. -/
theorem reserve (r : ℕ → ℕ) {j d s : ℕ} (hd : 1 ≤ d) (hs : s ≤ j)
    (hstep : ∀ i < j, (i+1)*r (i+1) ≤ (i+1+d)*r i) :
    (j+1)*r j ≤ (j+1)*r (j-s) + s*d*r j := by
  induction s with
  | zero => simp
  | succ s ih =>
    specialize ih (by omega)
    let l := j-(s+1)
    have e : j-s = l+1 := by unfold l; omega
    rw [e] at ih
    have hp := hstep l (by unfold l; omega)
    have h₁ := Nat.mul_le_mul_left (l+1) ih
    have h₂ := Nat.mul_le_mul_left (j+1) hp
    have h₃ : j+1 ≤ (s+1)*d+(l+1) := by
      have := Nat.le_mul_of_pos_right (s+1) hd
      unfold l
      omega
    have h₄ := Nat.mul_le_mul_right (d*r j) h₃
    apply Nat.le_of_mul_le_mul_left _ (show 0 < l+1+d by omega)
    change _ ≤ (l+1+d)*((j+1)*r l+(s+1)*d*r j)
    linarith

end EBlocks
