import ReturnDiagonalSurplus
import ReturnDiagonalLe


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

/-- A separate test for the stronger inverse problem. For each mutual
    reading from the unit column, ask for a reverse pair reproducing its
    next label. Bound only the surplus of the squared magnitude before
    applying the final compact reading. There is no diagonal witness rule. -/
def dg_checked (K : X → X → X → Prop) (e b : X) :=
  let Q := Links K
  ∀ x d, K x e d → K e x d →
    ∃ a h s t u j c k w,
      K a h s ∧ K h a t ∧ K s t u ∧ K d e u ∧
      Projective.pairing Q e s t j ∧ Projective.pairing Q e j j c ∧
      Projective.pairing Q e d d k ∧ Projective.plus Q e k b w ∧ NormTest Q e c w

/-- A failed match of the underlying scalar forces d ≤ b. -/
theorem dg_alternative (r : ReturnsAt K e f o) (sb : SquareValue (Links K) e f b)
    (test : dg_checked K e b) (fd : Adjoint (Links K) e f d d)
    (emit : ∃ x, K x e d) :
    (∃ s, Times (Links K) e f s s d) ∨ NormBelow (Links K) e f d b := by
  obtain ⟨p,anc,_,ag⟩ := geometry r
  obtain ⟨x,xe⟩ := emit
  have ex := (ag _ _ _).mpr (reverse_compact p ((ag _ _ _).mp xe) fd)
  obtain ⟨a,h,s,t,u,j,c,k,w,ah,ha,st,de,pair,jj,dd,kb,le⟩ := test x d xe ex
  have ts := Cycle.flip r ha ah
  obtain ⟨_,ss⟩ := p.product ts.1 ts.1
  obtain rfl := pair_unique p (line_pair p ts.1 ts ss) pair
  rcases axis_split p pair.1 fd.1 with eq|bad
  · exact .inl ⟨s,eq ▸ ss⟩
  obtain ⟨_,fj⟩ := adjoint_exists p pair.1
  obtain ⟨_,prod⟩ := p.product pair.1 fj.1
  obtain ⟨_,sq⟩ := p.product fd.1 fd.1
  obtain rfl := pair_unique p (line_pair p pair.1 fj prod) jj
  obtain rfl := pair_unique p (line_pair p fd.1 fd sq) dd
  obtain ⟨_,_,_,ed,nn,ln,kg⟩ := dg_surplus r st de pair fj fd prod sq bad
  have gb := (norm_add_iff p kg ((p.incidence.projective_plus p.moves _ _ _).mp kb)).mp
    ((norm_test p anc _ _).mp le)
  exact .inr (dg_le p anc (geometry r).2.2.1 sb ed nn ln gb)

/-- The zero reading removes the cube ambiguity at the pole outright. -/
theorem dg_pole (r : ReturnsAt K e f o) (test : dg_checked K e b) :
    ∃ m i, Plus (Links K) e f e m o ∧ Times (Links K) e f i i m := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨x,d,xe,ex,de,_⟩ := pp_pole r
  have neg := sy_cube_pole r xe de
  obtain ⟨a,h,s,t,u,_,_,_,_,ah,ha,st,du,_⟩ := test x d xe ex
  have same := datum_functional r.datum _ _ _ _ du de
  subst u
  have ts := Cycle.flip r ha ah
  obtain ⟨j,ss⟩ := p.product ts.1 ts.1
  have pair := line_pair p ts.1 ts ss
  obtain ⟨_,zero,ej⟩ := (anchor_edge p.incidence p.moves anc pair.1).mp
    ((pair_hit p pair).mp ((compact_link r).mp st))
  have step := (Seed.moves p.incidence p.moves).cancel p.origin
    (show Plus (Links K) e f e j o from p.pin zero ▸ ej) neg
  exact ⟨d,s,neg,step ▸ ss⟩

#print axioms dg_checked
#print axioms dg_alternative
#print axioms dg_pole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
