import RepeatResponse

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Repeat
open EdgeTest hiding Reports
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

open Common (Restrict)

theorem along_contact (r : ReturnsAt K e f o) (h : Reports K e o)
    (g : Corresponds D K K) (gi : Generator (Links K) e i) (di : D i i)
    (rx : Radial (Links K) e x) (xy : D x y) : x=y ∨ Links K x y := by
  have p := r.spine
  obtain ⟨d,de⟩ := (graph_iff r).mp g
  rcases p.split rx with z|live
  · exact .inl ((p.pin z).trans (p.pin ((d.origin xy).mp z)).symm)
  obtain ⟨U,s,⟨a,b,l,m,ab⟩,test⟩ := at_axis h ((p.aligned_axis x).mpr rx)
  obtain ⟨u,au⟩ := d.left a
  obtain ⟨v,bv⟩ := d.left b
  have uv := (d.edge au bv).mp ab
  have rv := push_radial p d de bv ((p.aligned_axis b).mp m.aligned)
  have pv := ((datum_axis_orbit r.datum).1 v ((p.aligned_axis v).mpr rv)).resolve_left
    (fun eq => p.origin u (eq ▸ links_swap uv))
  have second := test u v (Common.fixed_endpoint r s g gi di l au) pv uv
  have no : x≠o := fun eq => live (eq.symm ▸ p.origin)
  have one {z : X} (xz : D x z) : z=y :=
    p.axis (push_radial p d de xy rx) (d.same_row xz xy)
  rcases test a b l m ab with ax|bx|eq
  · subst a
    obtain rfl := one au
    rcases second with eq|eq|eq
    · exact .inl eq.symm
    · exact .inr (eq ▸ links_swap uv)
    exact (no eq).elim
  · subst b
    obtain rfl := one bv
    rcases second with eq|eq|eq
    · exact .inr (eq ▸ uv)
    · exact .inl eq.symm
    exact (no eq).elim
  exact (no eq).elim

theorem actions (r : ReturnsAt K e f o) (h : Reports K e o)
    (g : Corresponds D K K) (df : D f f) :
    (∀ x y, D x y → SameRow (Links K) x y) ∨
    ∀ x y, D x y → Twin (Links K) e f x y := by
  obtain ⟨_,⟨i,j,s,ij,_⟩,_⟩ := has_script h
  have gi := (generator_edge r.source.diagonal.tests).mpr ⟨j,s,ij⟩
  apply Common.action_cases r g df gi
  intro M m _ di
  exact Common.fixed_or_edge r m (along_contact r h m gi di)

theorem roots (r : ReturnsAt K e f o) (h : Reports K e o) : CentreRoots K := by
  obtain ⟨_,⟨i,j,s,ij,_⟩,_⟩ := has_script h
  have d := r.source.diagonal.tests
  exact (centre_roots_iff r.source).mpr
    (phase_tests_iff.mpr ⟨d,i,(generator_edge d).mpr ⟨j,s,ij⟩⟩)

/- An actual crossing of two points, seen at a comparison. The
   same relation acts on every table agreeing with the original. -/
theorem uniform (r : ReturnsAt K e f o) (h : Reports K e o) :
    ∃ x y a b, Twin (Links K) e f x y ∧ x≠y ∧ ∀ L, Agree K L →
      Corresponds (Twin (Links K) e f) L L ∧ L x a b ∧ ¬ L y a b := by
  obtain ⟨_,⟨i,j,s,ij,_⟩,_⟩ := has_script h
  have p := r.spine
  have anc := r.source.diagonal.tests.1.geometry.anchor
  have ad := (conjugate_iff p anc).mp ((projective_star_iff p).mp s)
  have vis : ∃ x y a b, Twin (Links K) e f x y ∧ K x a b ∧ ¬ K y a b := by
    rcases ij with ⟨z,w,k,row⟩|⟨z,w,k,row⟩
    · exact ⟨i,j,j,z,adjoint_motion p ad,k,
        fun v => Polar.clean p anc j (.inl ⟨z,w,v,row⟩)⟩
    exact ⟨j,i,i,z,adjoint_motion p (ad.reverse p),k,
      fun v => Polar.clean p anc i (.inl ⟨z,w,v,row⟩)⟩
  obtain ⟨x,y,a,b,d,k,no⟩ := vis
  obtain ⟨cover,move⟩ := (mirror_graph r).1
  refine ⟨x,y,a,b,d,fun eq => no (eq ▸ k),fun L eq =>
    ⟨⟨cover,?_⟩,(eq x a b).mp k,fun v => no ((eq y a b).mpr v)⟩⟩
  intro i j k u v w di dj dk
  exact (eq i j k).symm.trans ((move di dj dk).trans (eq u v w))

#print axioms along_contact
#print axioms actions
#print axioms roots
#print axioms uniform

end Repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
