import ReturnSingleStep
import ReturnSingleUnit
import ReturnSingleStage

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
def sgl_row (Q : X → X → Prop) (e : X) (D : X → X → Prop) :=
  ∀ x u v, D e u → D x v → ent_same Q e x u v

def sgl_frame (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧ sgl_axis Q e o ∧
  ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ sgl_row Q e D ∧ sgl_step Q e f M

theorem sgl_forward (frame : ent_frame Q e o M) : sgl_frame Q e o M := by
  have base := (ent_marked.mp frame).1
  obtain ⟨sym,step,⟨f,D,q,d,r,turn⟩,_,G,g,k,ek,ke⟩ := frame
  have test : ent_keep Q e o D := by
    intro a ra
    rcases r a ra with eq|⟨H,J,p,⟨x,y,u,v,xu,yv,xy,c⟩,pin⟩
    · exact .inl eq
    exact .inr ⟨H,J,p,⟨x,y,u,v,xu,yv,xy,(c H J p).mp xy⟩,pin⟩
  have prior := (ent_local sym step q d).mp test
  obtain ⟨bridge,all⟩ := sgl_rotate base step q d prior turn
  have out := ge_off sym (pmv_live d (pmx_live sym step)) q
  refine ⟨sym,step.1,step.2.1,sgl_required base,f,D,q,bridge,d.1,all e,?_⟩
  intro x u xu
  rcases rcl_split base step q d prior turn g ek ke xu with pos|eq|⟨xe,t,a,V,rt,ut,p,ra⟩
  · exact .inl pos
  · subst x
    obtain ⟨_,ne,axis,_⟩ := ent_facts base
    have rk := co_radial axis ne (g.1.aligned ek)
    exact .inr ⟨ke,.inl ⟨rk,(sgl_unit base rk ke).mpr ⟨G,g,ek⟩⟩⟩
  exact .inr ⟨xe,.inr ⟨t,a,V,rt,ut,pmv_bridge sym (pmv_axis prior) out p,p.1,ra⟩⟩

theorem sgl_upgrade (fr : sgl_frame Q e o M) (move : ¬ rb_still Q e) :
    ent_frame Q e o M := by
  obtain ⟨sym,m,oe,r,f,D,q,d,fe,test,split⟩ := fr
  obtain ⟨step,loc,proj,cal⟩ := sgl_local sym m oe q r split
  have b := sgl_stage sym step r q d fe
    (fun H J p x u v eu xv => (test x u v eu xv H J p).mp) loc proj move
  exact ent_marked.mpr ⟨b,(sgl_calibrate b).mpr (cal (ent_facts b).1)⟩

#print axioms sgl_row
#print axioms sgl_frame
#print axioms sgl_forward
#print axioms sgl_upgrade
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
