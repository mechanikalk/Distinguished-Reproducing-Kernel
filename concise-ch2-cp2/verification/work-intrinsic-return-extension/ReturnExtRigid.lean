import ReturnExtRadius
import ReturnExtPositive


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

variable {R S T U V : X → X → Prop}
variable {H : (X → X → Prop) → Prop}

/-- The two normalized components of the motion are unique.
    This concerns the radius b and the common multiplier d.
    No particular witness of b as a norm is singled out. -/
theorem ex_unique (r : ReturnsAt K e f o) (na : ¬ Origin (Links K) a)
    (sb : SquareValue (Links K) e f b) (sc : SquareValue (Links K) e f c)
    (ud : UnitFactor (Links K) e f d) (uu : UnitFactor (Links K) e f u)
    (db : Times (Links K) e f d b a) (uc : Times (Links K) e f u c a) :
    b=c ∧ d=u := by
  obtain ⟨p,_,comm,_⟩ := geometry r
  have bc := ex_positive_fixed r sb sc ud uu (comm db) (comm uc)
  subst c
  have nb := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr db) na).2
  exact ⟨rfl,p.cancel_right nb db uc⟩

variable {F : X → X → Prop}

/-- Coincidence of two path outputs on one live input determines
    the common motion on every point and also the intervening
    motion on every point, up to equality of rows. -/
theorem ex_rigid (r : ReturnsAt K e f o) (g : sc_pair (Links K) U V)
    (k : sc_pair (Links K) R S) (d : sc_pair (Links K) D D) (q : sc_pair (Links K) F F)
    (nx : ¬ Origin (Links K) x)
    (xz : U x z) (bz : V b z) (by' : D b y)
    (xw : R x w) (cw : S c w) (cy : F c y) :
    (∀ i a t, D i a → F i t → SameRow (Links K) a t) ∧
    ∀ i a t, Chain U (Reverse V) i a → Chain R (Reverse S) i t → SameRow (Links K) a t := by
  have p := r.spine
  have u := mi_lift r g
  have v := mi_lift r k
  have first := linked_join u (linked_reverse u.swap)
  have next := linked_join v (linked_reverse v.swap)
  have left := linked_join first (mi_lift r d)
  have right := linked_join next (mi_lift r q)
  have xy : Chain (Chain U (Reverse V)) D x y := ⟨b,⟨z,xz,bz⟩,by'⟩
  have xy' : Chain (Chain R (Reverse S)) F x y := ⟨c,⟨w,xw,cw⟩,cy⟩
  have all := (script_sign_determine r left right nx xy xy' (fun _ => Iff.rfl)).1
  obtain ⟨a,ea⟩ := left.1.1 e
  obtain ⟨t,et⟩ := right.1.1 e
  obtain ⟨ra,na,_⟩ := script_sign_linked_read r left ea
  have eq := p.axis ra (fun i => (all e a t ea et i).symm)
  subst t
  obtain ⟨i,h,ia⟩ := ea
  obtain ⟨j,l,ja⟩ := et
  obtain ⟨_,eu,iu⟩ := h
  obtain ⟨_,ev,jv⟩ := l
  obtain ⟨si,m,em,um,mi⟩ := ex_unit r g eu iu d ia
  obtain ⟨sj,n,en,un,nj⟩ := ex_unit r k ev jv q ja
  obtain ⟨ij,mn⟩ := ex_unique r na si sj um un mi nj
  subst j
  subst n
  exact ⟨(script_sign_determine r (mi_lift r d) (mi_lift r q) p.unit em en
    (fun _ => Iff.rfl)).1,(script_sign_determine r first next p.unit
      (show Chain U (Reverse V) e i from ⟨_,eu,iu⟩)
      (show Chain R (Reverse S) e i from ⟨_,ev,jv⟩) (fun _ => Iff.rfl)).1⟩

#print axioms ex_unique
#print axioms ex_rigid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
