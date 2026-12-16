import EdgeReturn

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

namespace EdgeTest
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

/- The same relation acts on all three slots. A change in the first
   slot alone must be detectable at some comparison. -/
def VisibleMotion (S : X → X → X → Prop) :=
  ∃ D, Corresponds D S S ∧ ∃ x y a b, D x y ∧ S x a b ∧ ¬ S y a b

theorem visible_along (eq : Agree K L) (h : VisibleMotion K) : VisibleMotion L := by
  obtain ⟨D,⟨cover,move⟩,x,y,a,b,d,k,no⟩ := h
  refine ⟨D,⟨cover,?_⟩,x,y,a,b,d,(eq x a b).mp k,fun v => no ((eq y a b).mpr v)⟩
  intro i j k u v w di dj dk
  exact (eq i j k).symm.trans ((move di dj dk).trans (eq u v w))

/- The mirror exchanges the two phases recognized by a script.
   At their incidence the diagonal comparison cannot have the same value. -/
theorem visible_mirror (r : ReturnsAt K e f o) (s : Script (Links K) e U) :
    VisibleMotion K := by
  obtain ⟨i,j,star,edge,_⟩ := s.1
  have p := r.spine
  have a := r.source.diagonal.tests.1.geometry.anchor
  have adj := (conjugate_iff p a).mp ((projective_star_iff p).mp star)
  refine ⟨_,(mirror_graph r).1,?_⟩
  rcases edge with ⟨z,w,k,row⟩|⟨z,w,k,row⟩
  · exact ⟨i,j,j,z,adjoint_motion p adj,k,
      fun v => Polar.clean p a j (.inl ⟨z,w,v,row⟩)⟩
  exact ⟨j,i,i,z,adjoint_motion p (adj.reverse p),k,
    fun v => Polar.clean p a i (.inl ⟨z,w,v,row⟩)⟩

/- A symmetry supplies a second entry. If the first input was the
   origin its distinguishable image cannot also be the origin. -/
theorem motion_hit (r : ReturnsAt K e f o) (h : VisibleMotion (Redo K e U)) :
    ∃ t, Intersects (Links K) e U t := by
  obtain ⟨D,⟨cover,move⟩,x,y,a,b,d,k,no⟩ := h
  rcases nonzero_input r.spine x with z|n
  · have ny : ¬ Origin (Links K) y := by
      intro w
      have xy := (r.spine.pin z).trans (r.spine.pin w).symm
      exact no (xy ▸ k)
    obtain ⟨_,da⟩ := cover.1 a
    obtain ⟨_,db⟩ := cover.1 b
    exact redo_hit r ((move d da db).mp k) (.inl ny)
  exact redo_hit r k (.inl n)

theorem all_from_motion (r : ReturnsAt K e f o) (p : Focus K e o)
    (test : ∀ U, Script (Links K) e U → VisibleMotion (Redo K e U)) :
    Conditions K e f o := by
  have hits (U) (s : Script (Links K) e U) := motion_hit r (test U s)
  have m : Fibres.Meets (Links K) e f := by
    refine ⟨?_,fun _ _ => ActionFrame.coverage r p,(germ_iff r).mp (ActionFrame.regular r p)⟩
    intro U run
    have d := r.source.diagonal.tests
    have tr := (MotionTest.trace_iff d).mpr ((axis_run d).mpr run)
    exact hits U ⟨tr.1,tr.2.1⟩
  exact Driven.complete_hits ((ActionFrame.criterion K).mpr ⟨r,m⟩) hits

#print axioms VisibleMotion
#print axioms visible_along
#print axioms visible_mirror
#print axioms motion_hit
#print axioms all_from_motion

end EdgeTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
