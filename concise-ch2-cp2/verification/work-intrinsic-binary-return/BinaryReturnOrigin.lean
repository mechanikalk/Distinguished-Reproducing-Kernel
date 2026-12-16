import BinaryReturnProbe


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

local notation "L" => Links K

theorem br_axis_hit (g : Agree K (br_table L e f o)) (xy : L x y) : ∃ t, L e t := by
  have idp : rl_pair L Eq Eq :=
    ⟨(unit_motion K).1,(unit_motion K).1,by
      rintro _ _ _ _ rfl rfl
      exact ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩⟩
  have cell {a b z : X} (h : K a b z) (ab : L a b) : ∃ t, L e t := by
    obtain ⟨_,_,_,_,_,_,_,⟨t,_,_,read,_⟩,_⟩ := (g _ _ _).mp h
    obtain ⟨u,eu,tu⟩ := (read Eq Eq idp).mp ⟨b,rfl,ab⟩
    exact ⟨t,links_swap (eu.symm ▸ tu)⟩
  rcases id xy with ⟨_,_,h,_⟩|⟨_,_,h,_⟩
  · exact cell h xy
  exact cell h (links_swap xy)

theorem br_thin (stop : br_stop L e f o t) : Thin L := by
  obtain ⟨_,_,_,g,h,_⟩ := stop
  have d : ProbeSymmetry L (SameRow L) :=
    ⟨fun _ => ⟨_,fun _ => Iff.rfl⟩,fun _ => ⟨_,fun _ => Iff.rfl⟩,
      fun l r => total_probe_rows links_swap l r⟩
  have remains := g (fun G _ _ => G (SameRow L)) d
    (fun _ _ _ _ _ i _ _ _ => ⟨i,fun _ => Iff.rfl⟩)
  exact fun x y a => (h _ remains x y a).2

theorem br_origin (stop : br_stop Q e f o t) (move : br_change Q) :
    ∃ z, Origin Q z := by
  obtain ⟨D,x,y,z,m,xy,xz,yz⟩ := move
  obtain ⟨_,_,_,g,h,_⟩ := stop
  exact (g (fun G _ _ => G D ∨ ∃ z, Origin Q z) (.inl m) (by
    rintro _ _ _ _ _ _ _ ⟨_,_,_,_,_,turn,_⟩ _
    obtain ⟨a,zero,_⟩ := turn.2.1
    exact .inr ⟨a,zero⟩)).resolve_left (fun fin => yz (((h _ fin x y xy).1 z).mp xz))

theorem br_setup (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (move : br_change L) (one : rl_once L e o) :
    Origin L o ∧ Thin L ∧ AxisOrbit K e o ∧ ∃ t, L e t := by
  obtain ⟨x,y,z,k⟩ := ob_active (part e)
  obtain ⟨_,_,_,_,_,_,stop,_⟩ := (g x y z).mp k
  obtain ⟨b,hb⟩ := br_origin stop move
  obtain ⟨_,_,_,_,_,_,hit,_⟩ := move
  obtain ⟨t,et⟩ := br_axis_hit g hit
  have live : ¬ Origin L e := fun no => no _ et
  have rad {a} (ra : Radial L e a) : a=o ∨ Partner K e a ∧ ∀ b, SameRow L a b → b=a := by
    rcases rl_one_hit one ra with eq|⟨⟨_,_,m,ea⟩,pin⟩
    · exact .inl eq
    exact .inr ⟨⟨_,_,br_lift g part m,ea⟩,pin⟩
  have bo := (rad (zero_axis hb)).resolve_right (fun q => q.1.live live hb)
  have ho : Origin L o := bo ▸ hb
  exact ⟨ho,br_thin stop,rl_axes_from rad ho live,t,et⟩

theorem br_unit (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o) : ConstantRow K o e := by
  obtain ⟨x,y,z,hz⟩ := ob_active (part e)
  obtain ⟨_,_,h,t,b,tick,stop,_,path⟩ := (g x y z).mp hz
  obtain ⟨_,_,_,_,m,oe,_⟩ := id tick
  have p : PencilTrack L e f o e h e t := by
    intro P init step
    apply path (fun _ y => P e y) init
    rintro a j c d prev ⟨_,_,_,i,_,_,_,q,_⟩ pulse
    have u : Grid L e f e o e := by
      obtain ⟨_,_,_,k,_,ck,_⟩ := q
      exact ⟨.inl rfl,zero_axis ho,ident,k,o,ck,zero_axis ho,ident,flip (m.along oe)⟩
    exact step e j e d prev ⟨e,i,e,i,u,q,u,q,fun _ _ l => l⟩ pulse
  intro j
  apply (g o j e).mpr
  refine ⟨br_axes g (part o),br_axes g (part j),h,t,e,tick,stop,
    ⟨o,_,zero_axis ho,?_,m,oe,oe⟩,p⟩
  exact fun _ _ _ => ⟨fun ⟨_,_,k⟩ => (ho _ k).elim,fun ⟨_,_,k⟩ => (ho _ k).elim⟩

#print axioms br_axis_hit
#print axioms br_thin
#print axioms br_origin
#print axioms br_setup
#print axioms br_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
