import UnitPeriod
import UnitShift
import UnitTurn
import UnitPhase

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- Use the old two-step test on the composite that first undoes H.
    A single test at e controls the value at i and the transverse square. -/
theorem un_move_root (w : un_marked Q e o f M D P)
    (p : sc_pair Q H J) (ei : H e i) (q : sc_pair Q A B) (ea : A e a) :
    ∃ G T t u v b, sc_pair Q G T ∧ G i t ∧ G t b ∧ SameRow Q b a ∧
      D i u ∧ D t v ∧ ∃ c, G u c ∧ SameRow Q v c := by
  have m := sc_join (rb_shift_back p) q
  obtain ⟨y,ey⟩ := m.1.1 e
  obtain ⟨G,T,x,r,s,h,ex,xy,er,xs,rs,_⟩ :=
    (w.2.2.2.2.2.2.2.2 y (m.1.aligned ey)).resolve_left (un_excluded w m ey)
  have g := un_exact w h
  obtain ⟨t,it⟩ := g.1.1 i
  obtain ⟨b,tb⟩ := g.1.1 t
  have ba := (un_faithful w (sc_join g g) m ⟨x,ex,xy⟩ ey am_refl).1 i i b a
    ⟨t,it,tb⟩ ⟨e,ei,ea⟩ am_refl
  obtain ⟨u,iu⟩ := w.2.2.2.2.1.left i
  obtain ⟨v,tv⟩ := w.2.2.2.2.1.left t
  obtain ⟨c,uc⟩ := g.1.1 u
  exact ⟨G,T,t,u,v,b,g,it,tb,ba,iu,tv,c,uc,un_turn w g ex er xs rs it iu tv uc⟩

/-- The unscaled grid supplies the complete grid at the intermediate
    mark. All closing paths have literal endpoints, even with aliases. -/
theorem un_grid_at (w : un_marked Q e o f M D P) (p : sc_pair Q H J)
    (ei : H e i) (ik : H i k) (ke : Q k e) :
    ∃ U, rw_grid Q i o (un_turn_sat Q D) U := by
  obtain ⟨U,phase,path⟩ := un_paths w p ei
  refine ⟨U,phase,?_⟩
  intro a ai
  have ae := total_aligned_flip ((p.1.2.2 ei a).mpr (total_aligned_flip ai))
  rcases un_axes w.2.2.2.2.2.2.2 ae with oa|⟨A,B,m,ea⟩
  · exact .inl (am_rev oa)
  obtain ⟨G,T,t,u,v,b,g,it,tb,ba,iu,tv,c,uc,vc⟩ := un_move_root w p ei (un_exact w m) ea
  obtain ⟨R,r,inc⟩ := am_full g
  have hit : Chain R R i a := ⟨t,inc _ _ _ _ it am_refl am_refl,inc _ _ _ _ tb am_refl ba⟩
  refine .inr ⟨R,T,t,u,v,pmv_of r,inc _ _ _ _ it am_refl am_refl,
    inc _ _ _ _ tb am_refl ba,⟨u,iu,am_refl⟩,⟨v,tv,am_refl⟩,inc _ _ _ _ uc am_refl (am_rev vc),
    ?_,path _ _ _ (sc_join r r) hit⟩
  intro contact
  obtain ⟨y,by'⟩ := g.1.1 b
  obtain ⟨z,yz⟩ := g.1.1 y
  have zi := un_period w p ei ik ke (sc_join g g) ⟨t,it,tb⟩ ((ba i).mpr contact) ⟨y,by',yz⟩
  exact ⟨y,inc _ _ _ _ by' ba am_refl,inc _ _ _ _ yz am_refl zi⟩

#print axioms un_move_root
#print axioms un_grid_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
