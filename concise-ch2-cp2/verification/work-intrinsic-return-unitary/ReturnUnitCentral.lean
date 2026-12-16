import ReturnUnitSign
import ReturnUnitColumn
import ReturnUnitProcess

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Involutivity up to rows passes through a presentation with repeated
labels. The middle two representatives need not be identical. -/
theorem uc_push_twice (b : Bridge Q R F) (d : sc_pair Q D D)
    (sq : ∀ x y z, D x y → D y z → SameRow Q x z) :
    ∀ a c v, ir_push F D a c → ir_push F D c v → SameRow R a v := by
  rintro a c v ⟨x,y,xa,yc,xy⟩ ⟨u,z,uc,zv,uz⟩
  obtain ⟨w,yw⟩ := d.1.1 y
  have yu := (ir_push_row b yc uc).mpr (fun _ => Iff.rfl)
  have wz := (ge_rows d yw uz).mp yu
  exact (ir_push_row b xa zv).mp (fun t => (sq _ _ _ xy yw t).trans (wz t))

/-- A sign on the separated chart commutes with every paired line
action. The base is sufficient, even before the unitary product test. -/
theorem uc_central (g : uc_base Q e o M) (d : sc_pair Q D D)
    (sq : ∀ x y z, D x y → D y z → SameRow Q x z)
    (h : sc_pair Q H J) : rs_natural Q D H := by
  obtain ⟨Y,R,F,E,I,O,b,sep,_,de,dz,p,_⟩ := uc_plane g
  have ax := rs_orbit_map b de dz sep (uc_initial g)
  intro x y u v t xu xy yt uv
  obtain ⟨a,xa⟩ := b.left x
  obtain ⟨l,yl⟩ := b.left y
  obtain ⟨c,uc⟩ := b.left u
  obtain ⟨w,vw⟩ := b.left v
  obtain ⟨z,tz⟩ := b.left t
  exact (ir_push_row b tz vw).mpr
    (uc_sign_motion p ax sep (ir_pair b d) (uc_push_twice b d sq) (ir_pair b h)
      (x:=a) (y:=l) (u:=c) ⟨_,_,xa,uc,xu⟩ ⟨_,_,xa,yl,xy⟩
        ⟨_,_,yl,tz,yt⟩ ⟨_,_,uc,vw,uv⟩)

/-- Changing polarity leaves the simultaneous line motions unchanged.
This conclusion does not use the pairwise order test on either face. -/
theorem uc_same_actions (sym : ∀ x y, Q x y → Q y x)
    (d : sc_pair Q D D) (g : uc_base (ProbeHit Q D) e o M) :
    sc_pair Q H H ↔ sc_pair (ProbeHit Q D) H H := by
  have key {J : X → X → Prop} (p : sc_pair (ProbeHit Q D) H J) :
      sc_pair Q H H ↔ sc_pair (ProbeHit Q D) H H :=
    uc_column_iff sym d (uc_central g (uc_column sym d)
      (fun _ _ _ xy yz => uc_twice sym d g.1 xy yz) p)
  constructor
  · intro h
    obtain ⟨_,p⟩ := uc_conjugate sym d h
    exact (key p).mp h
  exact fun h => (key h).mpr h

/-- One can perform every product test on the original incidence
without choosing any marks, displacement, or polarity for the test. -/
theorem uc_before (sym : ∀ x y, Q x y → Q y x)
    (d : sc_pair Q D D) (g : uc_base (ProbeHit Q D) e o M) :
    (∀ H J, sc_pair Q H H → sc_pair Q J J → co_overlap Q H J) ↔
      uc_process (ProbeHit Q D) e o M := by
  constructor
  · intro test
    refine ⟨g,?_⟩
    intro H J h j
    exact (uc_common d).mp (test H J ((uc_same_actions sym d g).mpr h)
      ((uc_same_actions sym d g).mpr j))
  intro t H J h j
  exact (uc_common d).mpr (t.2 H J ((uc_same_actions sym d g).mp h)
    ((uc_same_actions sym d g).mp j))

#print axioms uc_push_twice
#print axioms uc_central
#print axioms uc_same_actions
#print axioms uc_before
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
