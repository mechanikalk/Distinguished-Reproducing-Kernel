import NativeProjectiveBalanceSpread

/-! For a zero pairing the only adjoint test in the ratio is the test at the unit. Thus a frame suffices to recover the denominator inverse even without normalization. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {K : X → X → X → Prop}

def Leg (K : X → X → X → Prop) (e f o x y t : X) :=
  ∃ q, Ratios K e f o x y q t

theorem zero_leg (d : Frame K e f o) (g : Projective.pairing (KernelEdges K) e x y o)
    (hx : Projective.form (KernelEdges K) e true x x u)
    (hy : Projective.form (KernelEdges K) e true y y v)
    (w : Times (KernelEdges K) e f u v b) :
    Leg K e f o x y t ↔ Times (KernelEdges K) e f b t e := by
  have p := d.spine
  have one : Radial (KernelEdges K) e e := .inl rfl
  have ee := p.unit_pair one
  have compare {r s a c} (h : ShiftedTest K e f o r s a)
      (j : Projective.form (KernelEdges K) e true r s c) : a=c := by
    obtain ⟨_,_,_,only⟩ := form_value p true r s
    exact (only _ ((d.shifted_test r s a).mp h)).trans (only _ j).symm
  constructor
  · rintro ⟨_,_,⟨_,sx,_,sy,pd⟩,_,inv,_,num,_,test,_,prod,out,_⟩
    obtain rfl := compare sx hx
    obtain rfl := compare sy hy
    obtain rfl := p.incidence.rays.single (d.apply_iff.mp pd) w
    obtain rfl := compare num (zero_form p g)
    obtain rfl := pair_unique p (d.test_iff.mp test) ee
    obtain rfl := p.incidence.rays.single (d.apply_iff.mp prod) (p.unit_left one)
    have r := d.apply_iff.mp inv
    have eq := p.incidence.rays.single (d.apply_iff.mp out) (p.unit_left (product_axes r).2)
    exact eq.symm ▸ r
  · intro r
    have rt := (product_axes r).2
    obtain ⟨q,s⟩ := (Seed.moves p.incidence p.moves).solve p.origin rt one
    exact ⟨q,b,⟨u,(d.shifted_test _ _ _).mpr hx,v,(d.shifted_test _ _ _).mpr hy,d.apply_iff.mpr w⟩,
      t,d.apply_iff.mpr r,e,(d.shifted_test _ _ _).mpr (zero_form p g),e,d.test ee,
      e,d.apply_iff.mpr (p.unit_left one),d.apply_iff.mpr (p.unit_left rt),(shift_iff p).mpr s⟩

theorem base_leg (d : Frame K e f o) (hx : Projective.form (KernelEdges K) e true x x u) :
    Leg K e f o o x t ↔ Times (KernelEdges K) e f u t e := by
  have p := d.spine
  obtain ⟨_,ru,_,only⟩ := form_value p true x x
  have radial : Radial (KernelEdges K) e u := (only _ hx).symm ▸ ru
  exact zero_leg d (origin_pair p x) (origin_form p o) hx (p.unit_left radial)

#print axioms Leg
#print axioms zero_leg
#print axioms base_leg
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
