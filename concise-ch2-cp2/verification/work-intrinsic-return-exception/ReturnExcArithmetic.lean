import ReturnExcBridge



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


/-- The motion adds the unit to each point up to the observable row.
    The original carrier may have multiple names for one row. -/
theorem ex_add (h : ex_joint Q e o M) (x y : X) :
    IntrinsicSum Q e x y ↔ ∃ z, M x z ∧ SameRow Q z y := by
  obtain ⟨_,Y,R,G,E,F,O,d,sep,de,do',st,_⟩ := ir_iff.mp (ex_reconstruct h)
  have k := ex_present h d de do' sep
  have laws := sum_laws (sx_table st).spine
  obtain ⟨u,dx⟩ := d.left x
  obtain ⟨v,dy⟩ := d.left y
  apply (ir_carry_sum d de dx dy).trans
  constructor
  · intro s
    obtain ⟨z,xz⟩ := h.2.1.1.total x
    obtain ⟨w,dz⟩ := d.left z
    have t := (tr_add k u w).mpr ⟨w,⟨x,z,dx,dz,xz⟩,fun _ => Iff.rfl⟩
    exact ⟨z,xz,(ir_push_row d dz dy).mpr (laws.single t s)⟩
  rintro ⟨z,xz,row⟩
  obtain ⟨w,dz⟩ := d.left z
  exact (tr_add k u v).mpr ⟨w,⟨x,z,dx,dz,xz⟩,(ir_push_row d dz dy).mp row⟩

theorem ex_free (h : ex_joint Q e o M) (xy : M x y) : ¬ SameRow Q x y := by
  obtain ⟨_,_,_,_,_,_,_,d,sep,de,do',_⟩ := ir_iff.mp (ex_reconstruct h)
  obtain ⟨u,dx⟩ := d.left x
  obtain ⟨v,dy⟩ := d.left y
  exact fun row => tr_no_fixed (ex_present h d de do' sep) (x:=u) (y:=v)
    ⟨x,y,dx,dy,xy⟩ ((ir_push_row d dx dy).mp row)

/-- On the actual axis the motion is exactly the projective successor.
    The result compares point names themselves. -/
theorem ex_successor (h : ex_joint Q e o M) (rx : Radial Q e x) :
    M x y ↔ Projective.plus Q e e x y := by
  obtain ⟨p,Y,R,G,E,F,O,d,sep,de,do',st,_⟩ := ir_iff.mp (ex_reconstruct h)
  have k := ex_present h d de do' sep
  have q := (sx_table st).spine
  have s : DistinctAxis R E := fun _ row => sep _ _ row
  obtain ⟨a,dx⟩ := d.left x
  have ra := ir_carry_push_radial s d de dx rx
  have go {z : X} (xz : M x z) : Projective.plus Q e e x z := by
    obtain ⟨b,dz⟩ := d.left z
    exact (ir_carry_plus p s d de de dx dz).mpr
      ((q.incidence.projective_plus q.moves E a b).mpr
        ((tr_increment k st ra b).mp ⟨x,z,dx,dz,xz⟩))
  refine ⟨go,?_⟩
  intro t
  obtain ⟨z,xz⟩ := h.2.1.1.total x
  obtain ⟨b,dy⟩ := d.left y
  obtain ⟨c,dz⟩ := d.left z
  have same := (sum_laws q).single ((ir_carry_sum d de dx dz).mp (go xz).2.2.2)
    ((ir_carry_sum d de dx dy).mp t.2.2.2)
  exact p t.2.2.1 ((ir_push_row d dz dy).mpr same) ▸ xz

#print axioms ex_add
#print axioms ex_free
#print axioms ex_successor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
