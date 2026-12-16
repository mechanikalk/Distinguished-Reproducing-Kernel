import ReturnTurnColumns

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 1300000
set_option maxRecDepth 1400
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
variable {s n g : X}

variable {A B C G H J P T U V : X → X → Prop} {r q : X}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Change to a pair of axes without changing a pairing value. -/
theorem ts_rotate (p : Spine Q e f o) (anc : Anchor Q e) (x : X) :
    ∃ D y, Transport (Projective.pairing Q e) D ∧ D x y ∧ Radial Q e y := by
  obtain ⟨_,t,d,xt,rt⟩ := p.orbits.transitive x
  obtain ⟨u,eu⟩ := d.right e
  obtain ⟨v,fv⟩ := d.right f
  obtain ⟨a,ra,xu,_⟩ := pair_value p x u
  have xv := silent_pair p (silent_bridge d.flip xt fv
    (fun k r hit => p.origin _ (((p.low t).mp rt k r).mpr hit)))
  refine ⟨ReadAxes Q e f u v,a,⟨axes_total p u v,axes_onto p d.flip eu fv anc,?_⟩,
    ⟨a,o,xu,xv,p.row_zero ra⟩,ra⟩
  intro _ _ _ _ l r
  exact axes_pair p anc d.flip eu fv l r

/-- A rotation of the chart lifts to the original, possibly redundant,
    point labels. The lift preserves the entire probe reading. -/
theorem ts_lift (w : ls_marked Q e o f M D) (x : X) :
    ∃ V y, Bridge Q Q V ∧ V x y ∧ Radial Q e y ∧
      ∀ a b u v, V a u → V b v → ent_same Q a b u v := by
  have base := ls_base w
  obtain ⟨A,N,_,s,g⟩ := ent_origin (sgl_exact.mp (ls_frame.mp ⟨f,D,w⟩).1)
  obtain ⟨Y,R,F,E,I,O,d,sep,distinct,de,_,p,anc⟩ := uc_plane g
  obtain ⟨a,xa⟩ := d.left x
  obtain ⟨T,b,tr,ab,rb⟩ := ts_rotate p anc a
  obtain ⟨y,yb,_,ry⟩ := d.flip.ray de rb
  let V : X → X → Prop := fun x y => ∃ i j, F x i ∧ T i j ∧ F y j
  have ret : ∀ u v c z, V u c → V v z → ent_same Q u v c z := by
    rintro u v c z ⟨i,j,ui,ij,cj⟩ ⟨k,l,vk,kl,zl⟩
    obtain ⟨t,_,ik,_⟩ := pair_value p i k
    exact (ent_twist base s g).mp ((zcn_value g d de sep distinct p ui vk cj zl ik).mpr
      ((tr.2.2 ij kl t).mp ik))
  refine ⟨V,y,⟨?_,?_,fun a b => ent_forget (ret _ _ _ _ a b)⟩,⟨a,b,xa,ab,yb⟩,
    (lm_twist_ray base.1 s).mp ry,ret⟩
  · intro u
    obtain ⟨i,ui⟩ := d.left u
    obtain ⟨j,ij⟩ := tr.1 i
    obtain ⟨v,vj⟩ := d.right j
    exact ⟨v,i,j,ui,ij,vj⟩
  intro v
  obtain ⟨j,vj⟩ := d.left v
  obtain ⟨i,ij⟩ := tr.2.1 j
  obtain ⟨u,ui⟩ := d.right i
  exact ⟨u,i,j,ui,ij,vj⟩

#print axioms ts_rotate
#print axioms ts_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
