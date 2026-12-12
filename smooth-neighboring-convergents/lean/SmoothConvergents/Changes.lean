module

public import SmoothConvergents.Transfer

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset


variable {p v w n m : ℕ} {F : Finset ℕ}

theorem Signed.down (h : Signed (p^w) n 1) (hvw : v ≤ w) : Signed (p^v) n 1 := by
  let f := ZMod.castHom (pow_dvd_pow p hvw) (ZMod (p^v))
  rcases h with h|h
  · exact Or.inl (by simpa using congrArg f h)
  exact Or.inr (by simpa using congrArg f h)

theorem Signed.lift (h : Signed (p^v) n 1) (hv : 1 ≤ v) :
    Signed (p^(v+1)) (n^(2*p)) 1 := by
  have hh : (p:ℤ)^v ∣ (n:ℤ)^2-1 := by
    have he := Nat.ModEq.dvd h.square.symm
    push_cast at he
    exact he
  have hp := (dvd_pow_self (p:ℤ) (by omega : v ≠ 0)).trans hh
  have hg := dvd_geom_sum₂_self hp
  have hk := mul_dvd_mul hg hh
  rw [geom_sum₂_mul,one_pow,mul_comm (p:ℤ),← pow_succ,← pow_mul] at hk
  left
  rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq,eq_comm,← Nat.ModEq,Nat.modEq_iff_dvd]
  push_cast;exact hk

def Minima (p : ℕ) (F : Finset ℕ) (N : ℕ → ℕ) :=
  ∀ v, Minimum F (p^v) (N v)

variable {N : ℕ → ℕ}

theorem Minima.mono (h : Minima p F N) : Monotone N :=
  fun _ _ hle ↦ (h _).2 _ ⟨(h _).1.1,(h _).1.2.1,(h _).1.2.2.down hle⟩

theorem Minima.next (hp : p.Prime) (h : Minima p F N) (hv : 1 ≤ v) :
    N (v+1) ≤ N v^(2*p) := by
  have := hp.pos
  exact (h _).2 _ ⟨one_lt_pow₀ (h v).1.1 (by positivity),
    (h v).1.2.1.pow _,(h v).1.2.2.lift hv⟩

theorem Minima.jump (hp : p.Prime) (h : Minima p F N) (hv : 1 ≤ v) :
    ∃ w, v < w ∧ N v < N w ∧ N w ≤ N v^(2*p) := by
  classical
  have he : ∃ m, N v < N m := by
    let m := N v + 2
    have ht : m < p^m := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le m)
    have := (h m).1.large
    exact ⟨m,by unfold m at *;omega⟩
  let w := Nat.find he
  have hw : N v < N w := Nat.find_spec he
  have hvw := h.mono.reflect_lt hw
  have hh : N (w-1) ≤ N v := le_of_not_gt (Nat.find_min he (by change w-1<w;omega))
  have hl := h.next hp (by omega : 1 ≤ w-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ w)] at hl
  exact ⟨w,hvw,hw,hl.trans (Nat.pow_le_pow_left hh _)⟩

theorem Minima.sequence (hp : p.Prime) (h : Minima p F N) (hv : 1 ≤ v) :
    ∃ f : ℕ → ℕ, StrictMono (N ∘ f) ∧ ∀ i, v ≤ f i ∧ N (f i) ≤ N v^((2*p)^i) := by
  classical
  have step : ∀ m, ∃ w, 1 ≤ m → m < w ∧ N m < N w ∧ N w ≤ N m^(2*p) := by
    intro m
    by_cases hm : 1 ≤ m
    · obtain ⟨w,hw⟩ := h.jump hp hm
      exact ⟨w,fun _ ↦ hw⟩
    exact ⟨0,fun hh ↦ (hm hh).elim⟩
  choose g hg using step
  let f : ℕ → ℕ := Nat.rec v (fun _ z ↦ g z)
  have hf (i : ℕ) : v ≤ f i ∧ N (f i) ≤ N v^((2*p)^i) := by
    induction i with
    | zero => simp [f]
    | succ i ih =>
      obtain ⟨hl,_,hu⟩ := hg (f i) (hv.trans ih.1)
      rw [pow_succ,pow_mul]
      exact ⟨ih.1.trans hl.le,hu.trans (Nat.pow_le_pow_left ih.2 _)⟩
  exact ⟨f,strictMono_nat_of_lt_succ (fun i ↦ (hg (f i) (hv.trans (hf i).1)).2.1),hf⟩

end SmoothConvergents
