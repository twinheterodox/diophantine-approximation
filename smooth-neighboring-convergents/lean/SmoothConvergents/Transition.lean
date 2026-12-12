module

public import SmoothConvergents.Euclid
public import SmoothConvergents.Scales

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Set


open scoped Topology

/-- Both denominators are specified in lowest terms. -/
def Transition (x : ℝ) (P q Q : ℕ) :=
  ∃ n : ℕ, x.convergent n = (P:ℚ)/q ∧ (x.convergent n).den = q ∧
    (x.convergent (n+1)).den = Q

theorem make_pair (P q Q : ℕ) (hlt : q < Q) (h : Signed q (P*Q) 1) :
    ∃ R : ℤ, Neighbors P q R Q := by
  have hl : (q:ℤ) < Q := by exact_mod_cast hlt
  rcases h with h|h
  · have hd : (q:ℤ) ∣ (P:ℤ)*Q-1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast at h ⊢; exact sub_eq_zero.mpr h
    obtain ⟨R,hr⟩ := hd
    exact ⟨R,hl.le,Or.inr ⟨by linarith,hl⟩⟩
  have hd : (q:ℤ) ∣ (P:ℤ)*Q+1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at h ⊢;rw [h,neg_add_cancel]
  obtain ⟨R,hr⟩ := hd
  exact ⟨R,hl.le,Or.inl (by linarith)⟩

theorem transition_of_next {P q Q : ℕ} {R : ℤ} {x : ℝ} (hq : 0 < q)
    (h : Neighbors P q R Q) (hn : Next x (P/q) (R/Q)) : Transition x P q Q := by
  have hp : 0 < (q:ℤ) := by exact_mod_cast hq
  have H : IsCoprime (P:ℤ) q ∧ IsCoprime R Q := by
    rcases h.2 with h|⟨h,_⟩
    · exact ⟨⟨-(Q:ℤ),R,by linarith⟩,⟨q,-(P:ℤ),by linarith⟩⟩
    exact ⟨⟨Q,-R,by linarith⟩,⟨-(q:ℤ),P,by linarith⟩⟩
  have hd {a : ℤ} {b : ℕ} (hb : 0 < (b:ℤ)) (hc : IsCoprime a (b:ℤ)) :
      ((a:ℚ)/b).den = b := by
    have hm : a.natAbs.Coprime (b:ℤ).natAbs := Int.isCoprime_iff_gcd_eq_one.mp hc
    exact_mod_cast Rat.den_div_eq_of_coprime hb hm
  obtain ⟨n,hn,hk⟩ := hn
  refine ⟨n,hn,?_,?_⟩
  · rw [hn];simpa using hd hp H.1
  rw [hk];exact hd (hp.trans_le h.1) H.2

theorem patch (P q Q : ℕ) (hq : 0 < q) (hl : q < Q) (h : Signed q (P*Q) 1) :
    ∃ x : ℝ, ∀ᶠ y in 𝓝 x, Transition y P q Q ∧ |y-P/q| < 1/((q:ℝ)*Q) := by
  obtain ⟨R,hr⟩ := make_pair P q Q hl h
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast hq.trans hl
  let x := ((R:ℝ)*2+P)/(Q*2+q)
  let D := (R:ℝ)*q-P*Q
  have hd : |D| = 1 := by
    rcases hr.2 with h|⟨h,_⟩
    · have he : D = 1 := by unfold D;exact_mod_cast (show R*q-(P:ℤ)*Q=1 by linarith)
      rw [he,abs_one]
    have he : D = -1 := by unfold D;exact_mod_cast (show R*q-(P:ℤ)*Q = -1 by linarith)
    rw [he,abs_neg,abs_one]
  have hn : x*Q-R ≠ 0 := by
    have he : x*Q-R = -D/(Q*2+q) := by unfold x D;field_simp;ring
    rw [he]
    exact div_ne_zero (neg_ne_zero.mpr (by intro e;rw [e,abs_zero] at hd;norm_num at hd))
      (by positivity)
  let f := fun y : ℝ ↦ (P-y*q)/(y*Q-R)
  have he : f x = 2 := by
    apply (div_eq_iff hn).mpr
    unfold x;field_simp;ring
  have ht : |x-P/q| < 1/((q:ℝ)*Q) := by
    have he' : x-P/q = 2*D/((Q*2+q)*q) := by unfold x D;field_simp;ring
    rw [he',abs_div,abs_mul,hd,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by positivity : (0:ℝ)<(Q*2+q)*q)]
    field_simp;linarith
  have hf : ContinuousAt f x := by unfold f;fun_prop (disch := exact hn)
  have hu : ContinuousAt (fun y : ℝ ↦ y*Q-R) x := by fun_prop
  have hv : ContinuousAt (fun y : ℝ ↦ |y-P/q|) x := by fun_prop
  refine ⟨x,?_⟩
  filter_upwards [hf.eventually (lt_mem_nhds (by rw [he];norm_num : 1 < f x)),
    hu.eventually (eventually_ne_nhds hn),hv.eventually (gt_mem_nhds ht)] with y hy hy' hy''
  refine ⟨transition_of_next hq hr ?_,hy''⟩
  have ht : 1 < f y := hy
  have eq : f y * (y*Q-R) = P-y*q := div_mul_cancel₀ _ hy'
  have hw : y = point P q R Q (f y) := by
    unfold point;push_cast
    have : 0 < f y := by linarith
    apply (eq_div_iff (by positivity)).mpr
    linarith
  rw [hw]
  simpa using cylinder P q R Q (by exact_mod_cast hq) hr (f y) ht

end SmoothConvergents
