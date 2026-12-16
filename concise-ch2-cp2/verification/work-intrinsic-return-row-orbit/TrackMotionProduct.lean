import TrackMotion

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

/-- Simultaneously moving two factors multiplies the two targets. -/
theorem trm_pair (w : rw_marked Q e o f M D P)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o g y v)
    (xy : am_mul Q e o x y a) (uv : am_mul Q e o u v b) (dg : am_mul Q e o d g c) :
    trq_move Q e o c a b := by
  obtain ⟨px,pu,i,j,⟨k,uu,uk⟩,ui,xd⟩ := xu
  obtain ⟨py,pv,l,m,⟨n,vv,vn⟩,vl,yg⟩ := yv
  have pa := ro_times w px py xy
  have pb := ro_times w pu pv uv
  obtain ⟨p,kn,_⟩ := am_total w (cq_axis w (ro_times w pu pu uu)) n
  obtain ⟨q,il,_⟩ := am_total w (cq_axis w (ro_times w pu (ro_times w pu pu uu) uk)) l
  obtain ⟨r,jm,_⟩ := am_total w (am_closed w xd (ad_axis w dg)) m
  exact ⟨pa,pb,q,r,⟨p,rr_square_product w uu vv uv kn,aq_quad w uk vn uv kn il⟩,
    aq_quad w ui vl uv il jm,aq_quad w xd yg xy dg jm⟩


/-- With two inputs moving under the same target d, their product
    takes one step under d². All auxiliary products are row readings. -/
theorem trm_product (w : rw_marked Q e o f M D P)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (xy : am_mul Q e o x y a) (uv : am_mul Q e o u v b) (dd : am_mul Q e o d d c) :
    trq_move Q e o c a b := trm_pair w xu yv xy uv dd

/-- All four positions move simultaneously. Product comparison includes
    cross multiplication of two positive ratios. -/
theorem trm_cross (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (zr : trq_move Q e o d z r) (ts : trq_move Q e o d t s)
    (xy : am_mul Q e o x y a) (zt : am_mul Q e o z t b)
    (uv : am_mul Q e o u v i) (rs : am_mul Q e o r s j) :
    (SameRow Q a b ↔ SameRow Q i j) ∧ (ro_less Q e o a b ↔ ro_less Q e o i j) := by
  obtain ⟨_,dd,_⟩ := am_total w (cq_axis w pd) d
  have sq := ro_times w pd pd dd
  have ai := trm_product w xu yv xy uv dd
  have bj := trm_product w zr ts zt rs dd
  exact ⟨trm_rows w sq ai bj,trm_order w sq ai bj⟩

#print axioms trm_pair
#print axioms trm_product
#print axioms trm_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
