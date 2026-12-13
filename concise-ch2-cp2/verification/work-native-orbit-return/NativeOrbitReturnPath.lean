import NativeOrbitReturnPropagation

/-! A free final predicate on the second track. Neither scanning nor completion enters the two origin conclusions. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

variable {B : X → Prop}

def RawPath (K : X → X → X → Prop) (e f o : X) (B : X → Prop) (x y z : X) :=
  Address K e x ∧ Address K e y ∧
  ∃ h t b, JointEntry K e f o e e h ∧ B t ∧
    JointEntry K e f o x y b ∧ JointTrack K e f o b h z t

def PathEquation (K : X → X → X → Prop) (e f o : X) (B : X → Prop) :=
  Agree K (SaturatedRead K e f (RawPath K e f o B))

def HasPath (K : X → X → X → Prop) (e f o : X) (B : X → Prop) :=
  Populated (RawPath K e f o B)

def TableSwap (K : X → X → X → Prop) (e f : X) :=
  ∃ D, Transport K D ∧ D e f ∧ D f e

theorem path_rows (e f o : X) (B : X → Prop) (l : SameRow (Links K) x u)
    (r : SameRow (Links K) y v) (z : X) : RawPath K e f o B x y z ↔ RawPath K e f o B u v z :=
  and_congr (address_rows e l) (and_congr (address_rows e r)
    (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr (joint_entry_rows l r) Iff.rfl))))

theorem HasPath.slides (s : HasPath K e f o B) :
    ∃ M, Slide (Links K) f M ∧ M o e := by
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,_,m,me,_⟩,_⟩ := s
  exact ⟨_,m,me⟩

theorem PathEquation.motion (g : PathEquation K e f o B) : Transport K (Variation K e f) :=
  saturated_motion g

theorem PathEquation.joint (g : PathEquation K e f o B) (a : Same (Links K) e x y)
    (b : Same (Links K) f x y) : SameRow (Links K) x y :=
  fun t => (Transport.links g.motion).edge (.inr ⟨a,b⟩) (variation_self _ _ _ t)

theorem PathEquation.rows (g : PathEquation K e f o B) : Transport K (SameRow (Links K)) := by
  have j {x y : X} (r : SameRow (Links K) x y) : Variation K e f x y :=
    .inr ⟨fun t _ => r t,fun t _ => r t⟩
  exact ⟨fun x => ⟨x,fun _ => Iff.rfl⟩,fun x => ⟨x,fun _ => Iff.rfl⟩,
    fun a b => g.motion.2.2 (j a) (j b)⟩

theorem PathEquation.read (g : PathEquation K e f o B) : Agree K (RawPath K e f o B) :=
  fun x y z => (g x y z).trans (saturated_restore (L:=RawPath K e f o B)
    g.motion (fun _ _ _ _ => path_rows e f o B) x y z)

theorem PathEquation.productive (g : PathEquation K e f o B) : Populated K ↔ HasPath K e f o B :=
  ⟨fun ⟨_,_,_,h⟩ => ⟨_,_,_,(g.read _ _ _).mp h⟩,fun ⟨_,_,_,h⟩ => ⟨_,_,_,(g.read _ _ _).mpr h⟩⟩

theorem HasPath.constant_any (s : HasPath K e f o B) (ho : Origin (Links K) o)
    (a : Orient K e) (r : ∀ x y z, RawPath K e f o B x y z → K x y z) : ConstantRow K o e := by
  obtain ⟨_,_,_,_,_,h,t,_,tick,stop,_,path⟩ := s
  obtain ⟨w,M,sw,m,me,mh⟩ := tick
  intro x
  obtain ⟨y,⟨D,d,xy⟩,ay⟩ := a x
  obtain ⟨j,oj⟩ := d.1 o
  have hj := ((Transport.links d).origin oj).mp ho
  apply (d.2.2 oj xy e).mpr
  apply r
  refine ⟨aligned_address ⟨j,zero_axis hj,fun _ => Iff.rfl⟩,aligned_address ay,h,t,e,
    ⟨w,M,sw,m,me,mh⟩,stop,⟨o,M,⟨zero_axis ho,?_⟩,m,me,me⟩,
    joint_track_unit ho (m.along me) path⟩
  exact fun _ _ _ _ _ _ _ => ⟨fun l => (hj _ l).elim,fun l => (ho _ l).elim⟩

#print axioms RawPath
#print axioms PathEquation
#print axioms HasPath
#print axioms TableSwap
#print axioms path_rows
#print axioms HasPath.slides
#print axioms PathEquation.motion
#print axioms PathEquation.joint
#print axioms PathEquation.rows
#print axioms PathEquation.read
#print axioms PathEquation.productive
#print axioms HasPath.constant_any
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
