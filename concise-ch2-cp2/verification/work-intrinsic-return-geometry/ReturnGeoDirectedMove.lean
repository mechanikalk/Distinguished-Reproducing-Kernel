import ReturnGeoDirected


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


variable {J : X → X → Prop} {S : X → Prop}

variable {M N : X → X → Prop}

variable (p : ge_direct_map Q J)
include p

variable (sep : ∀ {a b}, SameRow Q a b → a=b)
include sep

theorem ge_direct_lift (xy : J x y) (k : X) : Aligned Q k x ↔ Aligned Q k y := by
  have convert {a b : X} (ab : J a b) (r : Aligned Q k a) : Aligned Q k b := by
    obtain ⟨z,rz,row⟩ := r
    have eq := sep row
    exact ⟨b,(p.2.2.2 ab k).mp (eq ▸ rz),fun _ => Iff.rfl⟩
  exact ⟨convert xy,convert (p.2.1 xy)⟩

theorem ge_direct_motion (n : LineMotion Q N) :
    LineMotion Q (fun a b => ∃ x y, J a x ∧ J b y ∧ N x y) := by
  constructor
  · intro a
    obtain ⟨x,ax⟩ := p.1 a
    obtain ⟨y,xy⟩ := n.1 x
    obtain ⟨b,yb⟩ := p.1 y
    exact ⟨b,x,y,ax,p.2.1 yb,xy⟩
  constructor
  · intro b
    obtain ⟨y,by'⟩ := p.1 b
    obtain ⟨x,xy⟩ := n.2.1 y
    obtain ⟨a,xa⟩ := p.1 x
    exact ⟨a,x,y,p.2.1 xa,by',xy⟩
  rintro a b ⟨x,y,ax,by',xy⟩ k
  exact (ge_direct_lift p sep ax k).trans
    ((n.2.2 xy k).trans (ge_direct_lift p sep by' k).symm)

omit sep in
theorem ge_direct_motion_iff : LineMotion (ge_direct_twist Q J) N ↔ LineMotion Q N :=
  ⟨fun n => ⟨n.1,n.2.1,fun xy _ => (ge_direct_ali p).symm.trans
    ((n.2.2 xy _).trans (ge_direct_ali p))⟩,
   fun n => ⟨n.1,n.2.1,fun xy _ => (ge_direct_ali p).trans
    ((n.2.2 xy _).trans (ge_direct_ali p).symm)⟩⟩

theorem ge_direct_pair (m : sc_pair Q M N) :
    ∃ L, sc_pair (ge_direct_twist Q J) M L := by
  refine ⟨_,(ge_direct_motion_iff p).mpr m.1,
    (ge_direct_motion_iff p).mpr (ge_direct_motion p sep m.2.1),?_⟩
  rintro _ _ _ _ xy ⟨_,_,a,b,uv⟩
  exact (ge_direct_read p a).trans ((m.2.2 xy uv).trans (ge_direct_read p b).symm)

theorem ge_direct_back (m : sc_pair (ge_direct_twist Q J) M N) :
    ∃ L, sc_pair Q M L := by
  refine ⟨_,(ge_direct_motion_iff p).mp m.1,
    ge_direct_motion p sep ((ge_direct_motion_iff p).mp m.2.1),?_⟩
  rintro _ _ _ _ xy ⟨_,_,a,b,uv⟩
  exact (ge_direct_read p (p.2.1 a)).symm.trans
    ((m.2.2 xy uv).trans (ge_direct_read p (p.2.1 b)))

theorem ge_direct_turn (d : rb_turn Q D)
    (comm : ∀ {x y u v}, D x y → J x u → J y v → D u v) :
    rb_turn (ge_direct_twist Q J) D := by
  refine ⟨d.1,d.2.1,?_,?_⟩
  · intro a b u v au bv
    obtain ⟨x,bx⟩ := p.1 b
    obtain ⟨y,vy⟩ := p.1 v
    exact (ge_direct_read p bx).trans
      ((d.2.2.1 au (comm bv bx vy)).trans (ge_direct_read p vy).symm)
  intro A B m
  obtain ⟨_,r⟩ := ge_direct_back p sep m
  exact d.2.2.2 _ _ r

omit p sep

#print axioms ge_direct_lift
#print axioms ge_direct_motion
#print axioms ge_direct_motion_iff
#print axioms ge_direct_pair
#print axioms ge_direct_back
#print axioms ge_direct_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
