import ReturnSymStar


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

/-- Restrict growth to genuinely distinct rows with identical
    outputs in both orders. The anchor can be any live point. -/
def sy_pair (K : X → X → X → Prop) (h : X) :=
  ∀ x d, ¬ SameRow (Links K) x h → K x h d → K h x d →
    ∃ T, cl_larger K (fun z => z=h ∨ z=x) T

theorem sy_store (grow : sy_pair K h) : sy_star K h := by
  rintro M N pair ⟨x,s,t,new,xh,hx,hh,hit⟩
  obtain ⟨T,_,_,y,_,_,F,get,_,_,read⟩ := grow x s new xh hx
  obtain ⟨z,g⟩ := get s t ⟨x,h,.inr rfl,.inl rfl,xh⟩ ⟨h,h,.inl rfl,.inl rfl,hh⟩
  obtain ⟨_,_,_,_,u,v,_,_,zy,yz,same,_⟩ := read _ _ g
  exact ⟨z,y,u,v,zy,yz,pair.probe_dilate.mpr
    ((same _ pair.dilate).mp (pair.probe_dilate.mp hit))⟩

theorem sy_pair_iff (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    sy_pair K h ↔ cl_full K := by
  refine ⟨fun g => (sy_star_iff r nh).mp (sy_store g),?_⟩
  exact fun full x _ _ _ _ => cl_extend r full (Release.insert x (Release.single h)) ⟨h,.inl rfl⟩

theorem sy_growth (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    sy_pair K h ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T :=
  (sy_pair_iff r nh).trans (cl_finite_iff r)

theorem sy_unmarked : cl_datum K ↔ WholeComparison K ∧ ∃ h x, Links K h x ∧ sy_pair K h := by
  constructor
  · rintro d
    obtain ⟨w,h,x,hx,g⟩ := d
    obtain ⟨_,_,_,r⟩ := comparison_one.mp w
    exact ⟨w,h,x,hx,(sy_pair_iff r (fun z => z x hx)).mpr ((cl_star_iff r (fun z => z x hx)).mp g)⟩
  rintro ⟨w,h,x,hx,g⟩
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  exact cl_exact.mpr ⟨w,(sy_pair_iff r (fun z => z x hx)).mp g⟩

#print axioms sy_pair
#print axioms sy_store
#print axioms sy_pair_iff
#print axioms sy_growth
#print axioms sy_unmarked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
