import ReturnCalLabel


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

/-- Equal spreads and equal quadrances agree as tests on the returned
    table. The unit in the complement identity is the same at both legs. -/
theorem ca_complement (r : ReturnsAt K e f o) (x y u v : X) :
    (∃ s, ReadS K x y s ∧ ReadS K u v s) ↔ ∃ q, ReadQ K x y q ∧ ReadQ K u v q := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  obtain ⟨rq,rs⟩ := read_both p anc ab true ag
  have add := p.incidence.projective_plus p.moves
  have op := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨s,g,h⟩
    obtain ⟨q,l⟩ := (rs _ _ _).mp g
    obtain ⟨w,k⟩ := (rs _ _ _).mp h
    have eq : q=w := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,a⟩ := l
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,b⟩ := k
      exact op.cancel p.origin ((add _ _ _).mp a) ((add _ _ _).mp b)
    subst w
    exact ⟨_,(rq _ _ _).mpr ⟨_,l⟩,(rq _ _ _).mpr ⟨_,k⟩⟩
  rintro ⟨q,g,h⟩
  obtain ⟨s,l⟩ := (rq _ _ _).mp g
  obtain ⟨t,k⟩ := (rq _ _ _).mp h
  have eq : s=t := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,a⟩ := l
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,b⟩ := k
    exact op.cancel p.origin (op.commute p.origin ((add _ _ _).mp a))
      (op.commute p.origin ((add _ _ _).mp b))
  subst t
  exact ⟨_,(rs _ _ _).mpr ⟨_,l⟩,(rs _ _ _).mpr ⟨_,k⟩⟩

theorem ca_quadrance (r : ReturnsAt K e f o) :
    ca_leg K o x y t ↔ K y x t ∧ K y y t ∧ ∃ q, ReadQ K o y q ∧ ReadQ K y x q :=
  and_congr Iff.rfl (and_congr Iff.rfl (ca_complement r o y y x))

/-- Even across different witnesses, all common quadrance readings agree. -/
theorem ca_equal (r : ReturnsAt K e f o) (a : ca_leg K o x y t) (b : ca_leg K o x z u)
    {i j : X} (l : ReadQ K o y i) (k : ReadQ K o z j) : i=j := by
  obtain rfl := ca_unique r a b
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  obtain ⟨rq,rs⟩ := read_both p anc ab true ag
  obtain ⟨_,hy,cy⟩ := (ag _ _ _).mp a.2.1
  obtain ⟨_,hz,cz⟩ := (ag _ _ _).mp b.2.1
  obtain rfl := fixed_cubic p anc ab (norm_square_fixed p (ca_height p anc hy))
    (norm_square_fixed p (ca_height p anc hz)) cy cz
  obtain ⟨s,oy,_⟩ := a.2.2
  have oz := (rs o z s).mpr ((base_spread p anc hz).mpr
    ((base_spread p anc hy).mp ((rs o y s).mp oy)))
  obtain ⟨q,yy,zz⟩ := (ca_complement r o y o z).mp ⟨s,oy,oz⟩
  have uniq {x i j : X} (a : ReadQ K o x i) (b : ReadQ K o x j) : i=j := by
    obtain ⟨_,_,_,only⟩ := metric_value p anc o x
    obtain ⟨_,ma⟩ := (rq _ _ _).mp a
    obtain ⟨_,mb⟩ := (rq _ _ _).mp b
    exact ((only _ _ ma).1).trans ((only _ _ mb).1).symm
  exact (uniq l yy).trans (uniq zz k)

#print axioms ca_complement
#print axioms ca_quadrance
#print axioms ca_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
