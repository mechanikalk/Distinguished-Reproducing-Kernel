import RayInside

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}

open NativeIncidencePlane (Same)
open Release
variable {r₁ r₂ q s : X}


/-- In the returning relation the compact zero recovers the original
    link in the given order, even without reversing either point. -/
theorem compact_link (r : ReturnsAt K e f o) : K x y o ↔ Links K x y := by
  have p := r.spine
  refine ⟨fun h => .inl ⟨o,e,h,r.1.1⟩,?_⟩
  intro h
  obtain ⟨a,b,k,row⟩ := (datum_links r.datum x y).mp h
  have eq := datum_functional r.datum _ _ _ _ (row o)
    (Range.copy_entry r (r.1.1 a) (pair_zero_left p a)
      (square_zero_flip p (pair_zero_left p a)))
  obtain rfl := p.pin ((Temperature.ball_compact_unit r (row a)).mp eq)
  exact k

theorem cancel_offset (p : Spine Q e f o)
    (neg : Plus Q e f a b o) (sum : Plus Q e f b c d) : Plus Q e f a d c := by
  have op := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  have rc := ((plus _ _ _).mpr sum).2.1
  obtain ⟨w,aw⟩ := op.sum_exists p.origin ((plus _ _ _).mpr neg).1 sum.1
  obtain rfl := p.plus_assoc neg sum (op.commute p.origin (op.plus_zero rc p.origin)) aw
  exact aw

/-- The two signs give the same uncubed entry when the rotation
    crosses the pairing. -/
theorem transpose_forms (p : Spine Q e f o) (xu : Cycle.Plane Q e f o x u)
    (yv : Cycle.Plane Q e f o y v) :
    Projective.form Q e true u y c ↔ Projective.form Q e false x v c := by
  have op := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  obtain ⟨a,_,uy,_⟩ := pair_value p u y
  obtain ⟨b,_,xv,_⟩ := pair_value p x v
  have neg := plane_skew p xu yv uy xv
  constructor
  · rintro ⟨_,py,s⟩
    obtain rfl := pair_unique p uy py
    exact ⟨b,xv,(plus _ _ _).mpr (cancel_offset p (op.commute p.origin neg)
      (op.commute p.origin ((plus e a c).mp s)))⟩
  rintro ⟨_,pv,s⟩
  obtain rfl := pair_unique p xv pv
  exact ⟨a,uy,(plus _ _ _).mpr (op.commute p.origin
    (cancel_offset p neg ((plus b c e).mp s)))⟩

/-- The negative value is the reciprocal of the transposed compact
    value, with the origin recorded for a pole. -/
theorem transpose_labels (r : ReturnsAt K e f o)
    (xu : Cycle.Plane (Links K) e f o x u) (yv : Cycle.Plane (Links K) e f o y v) :
    Dual (Links K) e false x v b ↔ ∃ a, K u y a ∧
      ((Origin (Links K) a ∧ Origin (Links K) b) ∨ Projective.inverse (Links K) e a b) := by
  obtain ⟨p,_,_,ag⟩ := geometry r
  constructor
  · rintro ⟨c,h,a,cu,inv⟩
    exact ⟨a,(ag _ _ _).mpr ⟨c,(transpose_forms p xu yv).mpr h,cu⟩,inv⟩
  rintro ⟨a,k,inv⟩
  obtain ⟨c,h,cu⟩ := (ag _ _ _).mp k
  exact ⟨c,(transpose_forms p xu yv).mp h,a,cu,inv⟩

theorem transpose_pole (r : ReturnsAt K e f o)
    (xu : Cycle.Plane (Links K) e f o x u) (yv : Cycle.Plane (Links K) e f o y v) :
    K u y o ↔ Dual (Links K) e false x v o := by
  have p := r.spine
  refine Iff.trans ?_ (transpose_labels r xu yv).symm
  refine ⟨fun h => ⟨o,h,.inl ⟨p.origin,p.origin⟩⟩,?_⟩
  rintro ⟨a,k,z|inv⟩
  · exact p.pin z.1 ▸ k
  exact ((live_factors p inv p.unit).2 p.origin).elim

#print axioms compact_link
#print axioms cancel_offset
#print axioms transpose_forms
#print axioms transpose_labels
#print axioms transpose_pole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
