import ReturnMidAddition


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {L : X → X → X → Prop}

variable {R S T U V : X → X → Prop}


/-- A second observable in a single incidence graph. The point,
    its opposite and the origin are specified inside this graph. -/
def mi_antipodal (Q : X → X → Prop) :=
  ∃ x y z, Origin Q z ∧ IntrinsicSum Q x y z ∧ Q y x

theorem mi_antipodal_map (d : Bridge Q R T) (h : mi_antipodal Q) : mi_antipodal R := by
  obtain ⟨x,y,z,zo,sum,hit⟩ := h
  obtain ⟨a,xa⟩ := d.left x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨c,zc⟩ := d.left z
  exact ⟨a,b,c,(d.origin zc).mp zo,(ir_carry_sum d xa yb zc).mp sum,(d.edge yb xa).mp hit⟩

theorem mi_diagonal_map (d : Bridge Q R T) (h : ∃ x, Q x x) : ∃ y, R y y := by
  obtain ⟨x,hit⟩ := h
  obtain ⟨a,xa⟩ := d.left x
  exact ⟨a,(d.edge xa xa).mp hit⟩

theorem mi_loop (r : ReturnsAt K e f o) :
    (∃ x, ProbeHit (Links K) M x x) ↔ mi_contact K o M (Reverse M) := by
  constructor
  · rintro ⟨x,y,xy,h⟩
    exact ⟨x,y,xy,xy,(compact_link r).mpr h⟩
  rintro ⟨x,y,xy,_,h⟩
  exact ⟨x,y,xy,(compact_link r).mp h⟩

theorem mi_anti (du : Partners K L e f o) (m : sc_pair (Links K) M N) :
    mi_antipodal (ProbeHit (Links K) M) ↔ mi_contact L o M (Reverse M) := by
  have r := datum_returns_at du.1
  obtain ⟨p,anc,_⟩ := geometry r
  have sym : ∀ x y, Links K x y → Links K y x := fun _ _ => links_swap
  have pole (x y : X) : L x y o ↔ Projective.pairing (Links K) e x y e :=
    (sd_pair_dual du x y o).trans (SignedFrame.signed_zero_unit p)
  constructor
  · rintro ⟨x,y,z,zo,sum,v,xv,yv⟩
    have eq := p.pin ((mi_origin m).mp zo)
    subst z
    have turn := (half_iff p x y).mpr ((mi_sum sym m).mp sum)
    exact ⟨x,v,xv,xv,(pole x v).mpr ((pole_left p anc turn v).mp yv)⟩
  rintro ⟨x,v,xv,_,h⟩
  obtain ⟨y,xy⟩ := (half_turn p).1.total x
  exact ⟨x,y,o,(mi_origin m).mpr p.origin,(mi_sum sym m).mpr ((half_iff p x y).mp xy),
    v,xv,(pole_left p anc xy v).mpr ((pole x v).mp h)⟩

theorem mi_id (Q : X → X → Prop) : sc_pair Q Eq (Reverse Eq) :=
  ⟨(sc_refl Q).1,⟨fun x => ⟨x,rfl⟩,fun y => ⟨y,rfl⟩,fun h k => h ▸ Iff.rfl⟩,
    fun h k => by cases h; cases k; exact Iff.rfl⟩

#print axioms mi_antipodal
#print axioms mi_antipodal_map
#print axioms mi_diagonal_map
#print axioms mi_loop
#print axioms mi_anti
#print axioms mi_id
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
