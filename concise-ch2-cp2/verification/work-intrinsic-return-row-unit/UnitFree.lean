import UnitSelect
import ReturnArithmeticVertical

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

/-- Without the period condition every nonblank scalar is a possible
    reference. The same motion moves the transverse mark with it. -/
theorem un_axis_at (w : rw_marked Q e o f M D P) (ai : Aligned Q e i)
    (ni : ¬ SameRow Q i o) : un_at Q i := by
  obtain ⟨H,J,p,ei⟩ := (ra_axis w ai).resolve_left ni
  obtain ⟨j,fj⟩ := p.1.1 f
  have a := un_forget w
  obtain ⟨N,m,oi,step⟩ := un_move_shift a p ei fj
  have d := w.2.2.2.2.1
  obtain ⟨b,jb⟩ := d.left j
  have ib := av_linear w (am_of p ei fj) w.2.2.2.2.2.1 jb
  have ji : un_turn_sat Q D j i := ⟨b,jb,am_congr w ib (am_one_right w ai) am_refl am_refl⟩
  have quiet := oc_quiet w.1 p fj w.2.2.2.1
  obtain ⟨U,phase,path⟩ := un_paths a p ei
  refine ⟨o,j,N,un_turn_sat Q D,U,w.1,m,oi,?_,un_turn_bridge d w.1,ji,step,phase,?_⟩
  · intro t rt jt
    obtain ⟨v,r,h⟩ := total_aligned_flip ((p.1.2.2 ei t).mpr (total_aligned_flip (rw_align rt)))
    exact quiet v r ((rw_column w.1 h).mpr jt)
  intro x ix
  have ex := total_aligned_flip ((p.1.2.2 ei x).mpr (total_aligned_flip ix))
  rcases ra_axis w ex with xo|⟨A,B,t,ea⟩
  · exact .inl xo
  obtain ⟨G,T,l,u,v,b,g,il,lb,bx,iu,lv,c,uc,vc⟩ := un_move_root a p ei t ea
  obtain ⟨R,r,inc⟩ := ge_saturate g
  have first := inc _ _ _ il am_refl
  have second := inc _ _ _ lb bx
  exact .inr ⟨R,T,l,u,v,pmv_of r,first,second,⟨u,iu,am_refl⟩,⟨v,lv,am_refl⟩,
    inc _ _ _ uc (am_rev vc),path _ _ _ (sc_join r r) ⟨l,first,second⟩⟩

/-- Even off the original axis the starting mark carries no length
    constraint once the period clause has been removed. -/
theorem un_free (w : rw_marked Q e o f M D P) : un_at Q x ↔ ∃ y, Q x y := by
  constructor
  · rintro ⟨_,_,_,_,_,a⟩
    exact (pmx_contact a.1 (un_step a) a.2.2.2.1).1.imp fun _ h => a.1 _ _ h
  rintro ⟨y,xy⟩
  obtain ⟨b,V,v,xb,eb⟩ := rs_turns w (ra_origin w) x
  obtain ⟨c,ce⟩ := v.right e
  obtain ⟨_,_,_,_,_,r⟩ := rw_transfer v.flip ce (show rw_at Q e from ⟨o,f,M,D,P,w⟩)
  exact un_axis_at r ((ir_aligned v ce xb).mpr eb) (fun h => (am_is_zero r).mpr h y xy)

#print axioms un_axis_at
#print axioms un_free
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
