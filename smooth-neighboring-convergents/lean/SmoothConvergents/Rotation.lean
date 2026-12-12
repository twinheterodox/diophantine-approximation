module

public import SmoothConvergents.Balanced
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Set


theorem log_prime {p : ℕ} (hp : p.Prime) : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)

theorem independent_logs (r s : ℕ) (hr : r.Prime) (hs : s.Prime) (hn : r ≠ s) :
    Irrational (log s / log r) := by
  rintro ⟨a,ha⟩
  have hpos : (0:ℝ) < a := ha.symm ▸ div_pos (log_prime hs) (log_prime hr)
  have hp := Rat.num_pos.mpr (show 0 < a by exact_mod_cast hpos)
  have hd := a.den_pos
  have h : (s:ℝ)^a.den = (r:ℝ)^a.num.toNat := by
    have hr' : 0 < (r:ℝ) := by exact_mod_cast hr.pos
    have hs' : 0 < (s:ℝ) := by exact_mod_cast hs.pos
    apply log_injOn_pos (show _ ∈ Ioi (0:ℝ) from pow_pos hs' _)
      (show _ ∈ Ioi (0:ℝ) from pow_pos hr' _)
    rw [log_pow,log_pow,← Int.cast_natCast (R:=ℝ) a.num.toNat,Int.toNat_of_nonneg hp.le]
    rw [Rat.cast_def] at ha
    have h₁ := log_prime hr
    field_simp at ha
    linarith
  have he : s^a.den = r^a.num.toNat := by exact_mod_cast h
  have hv : s ∣ r^a.num.toNat := he ▸ dvd_pow_self _ hd.ne'
  exact (hs.coprime_iff_not_dvd.mp ((Nat.coprime_primes hr hs).mpr hn).symm)
    (hs.dvd_of_dvd_pow hv)

theorem syndetic (x y l u : ℝ) (hx : 0 < x) (h : Irrational (y/x)) (hl : l < u) :
    ∃ M : ℕ, ∀ z : ℝ, ∃ n : ℕ, ∃ k : ℤ, n ≤ M ∧
      l+z < k*x+n*y ∧ k*x+n*y < u+z := by
  let _ : Fact (0 < x) := ⟨hx⟩
  let U := ((↑) : ℝ → AddCircle x) '' Ioo l u
  have hU : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hD : DenseRange (fun n : ℕ ↦ n • (y : AddCircle x)) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr h)
  let S (n : ℕ) := (fun z : AddCircle x ↦ n • (y : AddCircle x)-z) ⁻¹' U
  have ho (n : ℕ) : IsOpen (S n) := hU.preimage (continuous_const.sub continuous_id)
  have hc : univ ⊆ ⋃ n, S n := by
    intro z _
    obtain ⟨w,hw⟩ := (nonempty_Ioo.mpr hl).image ((↑) : ℝ → AddCircle x)
    obtain ⟨n,hn⟩ := hD.exists_mem_open (hU.preimage (continuous_id.sub (continuous_const (y:=z))))
      ⟨w+z,by change w+z-z ∈ U; rw [add_sub_cancel_right]; exact hw⟩
    exact mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover S ho hc
  refine ⟨F.sup id,?_⟩
  intro z
  obtain ⟨n,hh⟩ := mem_iUnion.mp (hF (mem_univ (z : AddCircle x)))
  obtain ⟨hn,v,hv,he⟩ := mem_iUnion.mp hh
  have hg : ((↑(v-(n • y-z)) : AddCircle x)) = 0 := by
    rw [AddCircle.coe_sub,AddCircle.coe_sub,AddCircle.coe_nsmul,he,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff x).mp hg
  rw [zsmul_eq_mul,nsmul_eq_mul] at hk
  exact ⟨n,k,Finset.le_sup (f:=id) hn,by linarith [hv.1],by linarith [hv.2]⟩

end SmoothConvergents
