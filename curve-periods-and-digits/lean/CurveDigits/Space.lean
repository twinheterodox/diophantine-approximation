module
public import CurveDigits.Copies
@[expose] public section
noncomputable section
namespace CurveDigits.Frame
open Finset Submodule
open scoped Classical
variable (w : Frame)

/-- A fixed list of weights with arbitrary finite support of shifts. -/
def space (Z : Finset w.Ω) : Submodule ℚ w.Ω :=
  span ℚ {x | ∃ z ∈ Z, ∃ g, x = z * w.u g}

theorem atom {Z : Finset w.Ω} {z} (hz : z ∈ Z) (g : w.G) :
    z * w.u g ∈ w.space Z := subset_span ⟨z,hz,g,rfl⟩

theorem base {Z : Finset w.Ω} {z} (hz : z ∈ Z) : z ∈ w.space Z := by
  simpa [w.origin] using w.atom hz 0

theorem mono {Z W : Finset w.Ω} (h : Z ⊆ W) : w.space Z ≤ w.space W := by
  apply span_le.mpr
  rintro _ ⟨z,hz,g,rfl⟩
  exact w.atom (h hz) g

theorem shifts {Z : Finset w.Ω} {x} (h : x ∈ w.space Z) (g : w.G) :
    x * w.u g ∈ w.space Z := by
  induction h using span_induction with
  | mem x hx =>
    obtain ⟨z,hz,a,rfl⟩ := hx
    rw [mul_assoc, w.shift, mul_left_comm, ← Rat.smul_def]
    exact smul_mem _ _ (w.atom hz _)
  | zero => simp
  | add _ _ _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul _ _ _ ih => rw [smul_mul_assoc]; exact smul_mem _ _ ih

abbrev approx (Z : Finset w.Ω) := closure (w.space Z : Set w.Ω)
def Good (x : w.Ω) : Prop := ∃ Z : Finset w.Ω, (∀ z ∈ Z, z ∈ w.L) ∧ x ∈ w.approx Z

theorem Good.weight {x : w.Ω} (hx : x ∈ w.L) : w.Good x :=
  ⟨{x},by simpa,subset_closure (w.base (mem_singleton_self _))⟩

theorem Good.add {x y : w.Ω} (hx : w.Good x) (hy : w.Good y) : w.Good (x+y) := by
  obtain ⟨Z,hZ,hx⟩ := hx
  obtain ⟨W,hW,hy⟩ := hy
  refine ⟨Z ∪ W,fun z hz => (mem_union.mp hz).elim (hZ z) (hW z),
    map_mem_closure₂ continuous_add hx hy ?_⟩
  exact fun _ ha _ hb => (w.space _).add_mem
    (w.mono subset_union_left ha) (w.mono subset_union_right hb)

theorem Good.mul {x y : w.Ω} (hx : w.Good x) (hy : w.Good y) : w.Good (x*y) := by
  obtain ⟨Z,hZ,hx⟩ := hx
  obtain ⟨W,hW,hy⟩ := hy
  let V := Z.image₂ (· * ·) W
  refine ⟨V,?_,map_mem_closure₂ continuous_mul hx hy ?_⟩
  · intro v hv
    obtain ⟨z,hz,t,ht,rfl⟩ := mem_image₂.mp hv
    exact w.L.mul_mem (hZ _ hz) (hW _ ht)
  intro a ha b hb
  change a * b ∈ w.space V
  induction ha, hb using span_induction₂ with
  | mem_mem a b ha hb =>
    obtain ⟨z,hz,g,rfl⟩ := ha
    obtain ⟨t,ht,k,rfl⟩ := hb
    rw [mul_mul_mul_comm, ← mul_assoc]
    exact w.shifts (w.atom (mem_image₂_of_mem hz ht) g) k
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ h k => rw [add_mul]; exact add_mem h k
  | add_right _ _ _ _ _ _ h k => rw [mul_add]; exact add_mem h k
  | smul_left _ _ _ _ _ h => rw [smul_mul_assoc]; exact smul_mem _ _ h
  | smul_right _ _ _ _ _ h => rw [mul_smul_comm]; exact smul_mem _ _ h

theorem cover {ι : Type} [Fintype ι] {x : ι → w.Ω} (hx : ∀ i, w.Good (x i)) :
    ∃ Z : Finset w.Ω, (∀ z ∈ Z, z ∈ w.L) ∧ ∀ i, x i ∈ w.approx Z := by
  choose Z hZ h using hx
  refine ⟨univ.biUnion Z,?_,fun i => closure_mono (w.mono
    (subset_biUnion_of_mem Z (mem_univ i))) (h i)⟩
  intro z hz
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
  exact hZ i _ hi

def slice (Z : Finset w.Ω) (T : Finset w.G) :=
  span ℚ (Set.range (w.point (fun z : Z => z.val) T))

theorem inc (Z : Finset w.Ω) {T U : Finset w.G} (h : T ⊆ U) :
    w.slice Z T ≤ w.slice Z U := by
  apply span_mono
  rintro _ ⟨⟨z,g⟩,rfl⟩
  exact ⟨(z,⟨_,h g.property⟩),rfl⟩

theorem support {Z : Finset w.Ω} {x} (hx : x ∈ w.space Z) :
    ∃ T, x ∈ w.slice Z T := by
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨z,hz,g,rfl⟩ := hx
    exact ⟨{g},subset_span ⟨(⟨z,hz⟩,⟨g,mem_singleton_self _⟩),rfl⟩⟩
  | zero => exact ⟨∅,zero_mem _⟩
  | add _ _ _ _ h k =>
    obtain ⟨T,h⟩ := h
    obtain ⟨U,k⟩ := k
    exact ⟨T ∪ U,add_mem (w.inc Z subset_union_left h) (w.inc Z subset_union_right k)⟩
  | smul _ _ _ h =>
    obtain ⟨T,h⟩ := h
    exact ⟨T,smul_mem _ _ h⟩
end CurveDigits.Frame
