import NativeStateSymmetryBase

/-! Two parallel motions fixing the origin commute on the whole marked axis once they commute at its unit. The supported scalar operations are unnecessary here. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem axial_central (p : Spine Q e f o) (c : Polar.Central Q e o)
    (ra : Radial Q e a) : Polar.Central Q a o := by
  intro M N m n mo no x y u v mx ny mu nv
  have comm : Abelian Q e f := (central_iff p).mp c
  obtain ⟨r,mr⟩ := m.total e
  obtain ⟨s,ns⟩ := n.total e
  have rx := p.parallel_product m mo mr ra mx
  have sy := p.parallel_product n no ns ra ny
  have ru := p.parallel_product m mo mr (product_axis sy) mu
  have sv := p.parallel_product n no ns (product_axis rx) nv
  obtain ⟨t,rs⟩ := p.product (product_axes rx).1 (product_axes sy).1
  exact p.incidence.rays.single (p.associate rs sy ru) (p.associate (comm rs) rx sv)

theorem axis_anchor (p : Spine Q e f o) (m : Anchor Q e) :
    ∃ a, Radial Q e a ∧ a≠e ∧ ¬ Origin Q a ∧ Anchor Q a ∧
      Q a e ∧ Projective.opposite Q e e a := by
  obtain ⟨z,a,hz,ra,h,t⟩ := id m
  obtain rfl := p.pin hz
  have sum : Projective.plus Q e a e z := ⟨ra,.inl rfl,zero_axis hz,h⟩
  have add := (p.incidence.projective_plus p.moves _ _ _).mp sum
  have rev := (Seed.moves p.incidence p.moves).commute hz add
  have w := (p.incidence.projective_plus p.moves _ _ _).mpr rev
  refine ⟨_,ra,fun eq => Polar.clean p m e (eq ▸ t),fun v => v _ t,
    ⟨z,e,hz,swap_radial ra,w.2.2.2,p.symmetric t⟩,t,z,hz,w⟩

theorem realization (p : Spine Q e f o) (h : Anchor Q e) (c : Polar.Central Q e o) :
    RealizesTable Q e f o (Dual Q e true) := by
  have comm : Abelian Q e f := (central_iff p).mp c
  exact ⟨(regenerate p h comm (fun _ _ _ => Iff.rfl)
      (L:=Dual Q e false) (fun _ _ _ => Iff.rfl)).1,dual_edges p h comm⟩

theorem presentation_iff :
    Presents Q e f o ↔ Spine Q e f o ∧ Anchor Q e ∧ Polar.Central Q e o := by
  constructor
  · intro d
    have t := d.realizes
    have a := datum_iff.mp t.1
    exact ⟨t.spine,t.anchor,central_under t.2.reverse ((central_iff a.1).mpr a.2.2.1)⟩
  · rintro ⟨p,m,c⟩
    exact (realization p m c).presents

#print axioms axial_central
#print axioms axis_anchor
#print axioms realization
#print axioms presentation_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
