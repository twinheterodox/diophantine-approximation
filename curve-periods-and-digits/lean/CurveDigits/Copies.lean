module
public import CurveDigits.Boxes
public import CurveDigits.Frame
@[expose] public section
noncomputable section
namespace CurveDigits.Frame
open Finset
open scoped Classical
variable (w : Frame) {d : Type} [Fintype d]

def point (z : d → w.Ω) (J : Finset w.G) (i : d × J) := z i.1 * w.u i.2

def earlier (j : d) (J : Finset w.G) (i k : d × J) :=
  i.2.val < k.2.val ∨ (i.2.val = k.2.val ∧ i.1 ≠ j ∧ k.1 = j)

def form (z : d → w.Ω) (T : Finset w.G) (c : d → w.G → ℂ) :=
  ∑ i : d × T, w.c (c i.1 i.2) * (z i.1 * w.u i.2)

/-- The shifted row with its pivot subtracted only uses earlier columns. -/
theorem triangular {F : Periods} (z : d → w.Ω) (T J : Finset w.G)
    (c : d → w.G → ℂ) (hc : ∀ i g, c i g ∈ F)
    (j : d) (q a : w.G) (hq : q ∈ T) (top : ∀ g ∈ T, g ≤ q)
    (pivot : c j q ≠ 0) (shifted : ∀ g ∈ T, a+g ∈ J) :
    ∃ b : ℂ, b ∈ F ∧ b ≠ 0 ∧ w.Comb F
      (w.point z J '' {i | w.earlier j J i (j, ⟨a+q,shifted q hq⟩)})
      (w.u a * w.form z T c - w.c b * (z j * w.u (a+q))) := by
  let f (i : d × T) := w.u a * (w.c (c i.1 i.2) * (z i.1 * w.u i.2))
  have eval (i : d × T) : f i = w.c (c i.1 i.2 * (w.factor a i.2 : ℂ)) *
      (z i.1 * w.u (a+i.2.val)) := by
    unfold f
    rw [map_mul, map_ratCast]
    linear_combination w.c (c i.1 i.2) * z i.1 * w.shift a i.2
  let k : d × T := (j,⟨q,hq⟩)
  refine ⟨c j q * (w.factor a q : ℂ), F.mul_mem (hc _ _) (F.algebraMap_mem _),
    mul_ne_zero pivot (by exact_mod_cast w.fnz a q), ?_⟩
  have he : w.c (c j q * (w.factor a q : ℂ)) * (z j * w.u (a+q)) = f k :=
    (eval k).symm
  rw [he, form, Finset.mul_sum]
  change w.Comb _ _ ((∑ i, f i) - f k)
  rw [← sum_erase_eq_sub (mem_univ k)]
  apply Comb.sum
  intro i hi
  rw [eval]
  apply Comb.term (F.mul_mem (hc _ _) (F.algebraMap_mem _))
  refine ⟨(i.1,⟨a+i.2,shifted _ i.2.property⟩), ?_, rfl⟩
  change a+i.2.val < a+q ∨ (a+i.2.val = a+q ∧ i.1 ≠ j ∧ j = j)
  rcases (top _ i.2.property).eq_or_lt with h | h
  · refine .inr ⟨by rw [h], fun he' => (mem_erase.mp hi).1 ?_, rfl⟩
    exact Prod.ext he' (Subtype.ext h)
  · exact .inl (add_lt_add_right h _)

def rows (z : d → w.Ω) (J H : Finset w.G) (j : d) (q : w.G) (ρ : w.Ω)
    (i : d × J) := if i.1 = j ∧ i.2.val - q ∈ H then w.u (i.2.val - q) * ρ
                   else w.point z J i

theorem copies {F : Periods} (st : w.Subspace F) (z : d → w.Ω)
    (hz : ∀ i, z i ∈ w.L ∧ w.integral (z i))
    (li : ∀ J : Finset w.G, LinearIndependent ℚ (w.point z J))
    (T J H : Finset w.G) (c : d → w.G → ℂ) (hc : ∀ i g, c i g ∈ F)
    (j : d) (q : w.G) (hq : q ∈ T) (top : ∀ g ∈ T, g ≤ q)
    (pivot : c j q ≠ 0) (shifted : ∀ a ∈ H, ∀ g ∈ T, a+g ∈ J) :
    (∏ i, w.p (w.point z J i)) ≤ ∏ i, ‖w.rows z J H j q (w.form z T c) i‖ := by
  apply st _ _ _ (w.earlier j J) _ _ _ (li J)
  · intro i
    unfold rows
    split
    · next h =>
      rcases i with ⟨k,t⟩
      change k = j ∧ t.val - q ∈ H at h
      obtain ⟨rfl,ht⟩ := h
      obtain ⟨b,hb,hb',hcomb⟩ := w.triangular z T J c hc k q (t.val-q)
        hq top pivot (shifted _ ht)
      refine ⟨b,hb,hb',?_⟩
      simpa only [sub_add_cancel, point, Subtype.coe_eta] using hcomb
    · refine ⟨1,F.one_mem,one_ne_zero,?_⟩
      rw [map_one, one_mul, sub_self]
      exact .zero
  · intro i
    simp [earlier]
  · intro i k l hik hkl
    unfold earlier at *
    rcases hik with h|⟨h,h',h''⟩ <;> rcases hkl with g|⟨g,g',g''⟩
    · exact .inl (h.trans g)
    · exact .inl (h.trans_eq g)
    · exact .inl (h.symm ▸ g)
    · exact (g' h'').elim
  · intro i
    exact ⟨w.L.mul_mem (hz i.1).1 (w.unit_mem _), w.stable _ _ (hz i.1).1 (hz i.1).2⟩
end CurveDigits.Frame
