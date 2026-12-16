import ReturnSymFixed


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

/-- Transport a fixed output to a single live anchor. The incoming
    comparison can be chosen symmetric and its row distinct. -/
theorem sy_ratio (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h)
    (xy : K x y d) (yx : K y x d) :
    ∃ j a t, ¬ SameRow (Links K) j h ∧ K j h a ∧ K h j a ∧ K h h t ∧
      SameProbes (Links K) a t d e := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨t,hh⟩ := Escape.table_value r h h
  obtain ⟨k,a,ke,same⟩ := cl_ratio r xy hh
  have fa : Adjoint (Links K) e f a a := by
    have ft := Cycle.flip r hh hh
    have ra := lg_radial r.2 ke
    obtain ⟨_,at'⟩ := p.product ra ft.1
    have eq := (probe_equal p (line_pair p ra ft at') (p.unit_pair (lg_radial r.2 xy))).mp same
    exact nr_fixed_div p ab ft (Cycle.flip r xy yx) (Temperature.diagonal r hh).2.2 (ab (eq ▸ at'))
  obtain ⟨_,ek⟩ := Escape.table_value r e k
  obtain rfl := adjoint_unique p (Cycle.flip r ke ek) fa
  obtain ⟨j,jh,hj,fresh⟩ := cl_at r nh ke ek (Release.single h)
  exact ⟨j,_,t,fresh _ rfl,jh,hj,hh,same⟩

/-- Only the successful comparisons on distinct symmetric pairs
    through h are tested. Even the output pair may be anywhere. -/
def sy_star (K : X → X → X → Prop) (h : X) :=
  ∀ M N, LinkedPair K M N →
    (∃ j a t, ¬ SameRow (Links K) j h ∧ K j h a ∧ K h j a ∧ K h h t ∧
      ProbeHit (Links K) M a t) →
    ∃ z w u v, K z w u ∧ K w z v ∧ ProbeHit (Links K) M u v

theorem sy_star_iff (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    sy_star K h ↔ cl_full K := by
  constructor
  · intro test
    apply (sy_roots r).mp
    intro a fa
    obtain ⟨p,_,ab,ag⟩ := geometry r
    rcases p.split fa.1 with ha|na
    · obtain rfl := p.pin ha
      exact ⟨_,p.times_zero_left (zero_axis p.origin)⟩
    obtain ⟨b,aa⟩ := p.product fa.1 fa.1
    obtain ⟨d,ba⟩ := p.product (product_axis aa) fa.1
    have mul := p.incidence.projective_times p.moves
    obtain ⟨x,xe⟩ := pp_emit r fa.1 (show Cube (Links K) e a d from
      ⟨b,(mul _ _ _).mpr aa,(mul _ _ _).mpr ba⟩)
    have fd := (fa.product p fa aa aa).product p fa ba (ab ba)
    have ex := (ag _ _ _).mpr (reverse_compact p ((ag _ _ _).mp xe) fd)
    obtain ⟨j,s,t,fresh,jh,hj,hh,eq⟩ := sy_ratio r nh xe ex
    have nd := p.product_nonzero (p.product_nonzero na na aa) na ba
    obtain ⟨D,dil,old⟩ := cl_test r (product_axis ba) nd
    obtain ⟨M,N,pair,same⟩ := cl_linked r dil old
    obtain ⟨_,_,u,v,zw,wz,hit⟩ := test M N pair
      ⟨j,s,t,fresh,jh,hj,hh,(same s t).mpr ((eq D dil).mpr old)⟩
    exact cl_divide p ab fa.1 na aa ba
      (cl_read r (product_axis ba) dil old zw wz ((same u v).mp hit))
  rintro full M N pair ⟨j,a,t,_,jh,_,hh,hit⟩
  obtain ⟨z,u,v,zh,hz,read⟩ := (cl_star_iff r nh).mpr full M N pair ⟨j,a,t,jh,hh,hit⟩
  exact ⟨z,h,u,v,zh,hz,read⟩

#print axioms sy_ratio
#print axioms sy_star
#print axioms sy_star_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
