import NativePolarTransportResponse

/-! The tangent identity at the origin pins the unit label. A vanishing form collapses both measured directions to the origin and forces its row to occur as output. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {K : X → X → X → Prop}
variable (p : Spine Q e f o)
include p

theorem tangent_origin (y w : X) : Tangent Q e o y w w := by
  obtain ⟨k,rk,g,_⟩ := pair_value p w y
  obtain ⟨D,d,de⟩ := p.moves.dilations k rk
  obtain ⟨_,m⟩ := p.moves.shifts
  exact ⟨k,g,o,⟨rk,D,o,d,de,p.incidence.origin_image p.moves d de p.origin,fun _ => Iff.rfl⟩,
    w,⟨_,m.toProbeSum,(m.zero p.origin w).2⟩,e,p.origin_form y,
    ⟨.inl rfl,Eq,w,identity_dilation Q,rfl,rfl,fun _ => Iff.rfl⟩⟩

theorem tangent_collapse (h : Projective.form Q e true x y o) (w : X) :
    Tangent Q e x y w o := by
  obtain ⟨k,rk,g,_⟩ := pair_value p w y
  obtain ⟨D,d,de⟩ := p.moves.dilations k rk
  obtain ⟨v,dv⟩ := d.total x
  obtain ⟨_,m⟩ := p.moves.shifts
  obtain ⟨u,add⟩ := m.total w v
  have zero : Dilation Q (fun _ z => z=o) := by
    refine ⟨fun _ => ⟨o,rfl⟩,?_,?_⟩
    · rintro _ _ rfl
      exact zero_axis p.origin
    · rintro _ _ _ _ _ _ _ rfl rfl
      exact ident
  exact ⟨k,g,v,⟨rk,D,v,d,de,dv,fun _ => Iff.rfl⟩,u,⟨_,m.toProbeSum,add⟩,o,h,
    ⟨zero_axis p.origin,_,o,zero,rfl,rfl,fun _ => Iff.rfl⟩⟩

theorem Tests.origin_row (k : Tests Q e f K) : ConstantRow K o e := by
  intro y
  obtain ⟨z,g⟩ := k.1 o y
  have eq := k.2.1 o y z g e f e (tangent_origin p y e) (tangent_origin p y f) (unit_area p)
  exact eq ▸ g

theorem Tests.form_edge (k : Tests Q e f K) (h : Projective.form Q e true x y o) :
    KernelEdges K x y := by
  obtain ⟨z,g⟩ := k.1 x y
  have ro : Radial Q e o := zero_axis p.origin
  have go := p.row_zero ro
  have m := p.times_zero_right ro
  have zero : Area Q e f o o o := ⟨_,_,_,_,_,_,go,go,m,m,
    (Seed.moves p.incidence p.moves).plus_zero ro p.origin⟩
  have eq := k.2.1 x y z g o o o (tangent_collapse p h e) (tangent_collapse p h f) zero
  exact ⟨o,e,eq ▸ g,k.origin_row p⟩

theorem Tests.anchor (k : Tests Q e f K) (edge : ∀ x, KernelEdges K x e → Q x e) :
    Anchor Q e := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨x,sum⟩ := m.solve p.origin (a:=e) (.inl rfl) (zero_axis p.origin)
  have neg := (p.incidence.projective_plus p.moves _ _ _).mpr (m.commute p.origin sum)
  exact ⟨o,x,p.origin,neg.1,neg.2.2.2,edge x (k.form_edge p (p.unit_form sum))⟩

#print axioms tangent_origin
#print axioms tangent_collapse
#print axioms Tests.origin_row
#print axioms Tests.form_edge
#print axioms Tests.anchor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
