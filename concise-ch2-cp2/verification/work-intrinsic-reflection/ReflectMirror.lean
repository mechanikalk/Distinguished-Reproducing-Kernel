import ReflectStable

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
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


variable {g : X → X}

/- Compare the reversal of a pair with the reversal on each of its
   two points. Their composite acts inside the original rows. -/
def pairWith (t : ∀ x, Twin Q e f x (g x)) (x : X) : Flag Q e f :=
  ⟨x,g x,t x⟩

def reflect (p : Spine Q e f o) (t : ∀ x, Twin Q e f x (g x))
    (u : Flag Q e f) : Flag Q e f :=
  ⟨g u.partner,g u.point,
    twin_replace p ((t u.partner).reverse p) (u.matchPoint.same p (t u.point))⟩

theorem pair_eq (u v : Flag Q e f) (a : u.point=v.point) (b : u.partner=v.partner) : u=v := by
  cases u
  cases v
  cases a
  cases b
  rfl

theorem reflect_twice (p : Spine Q e f o) (t : ∀ x, Twin Q e f x (g x))
    (inv : ∀ x, g (g x)=x) (u : Flag Q e f) : reflect p t (reflect p t u) = u :=
  pair_eq _ _ (inv u.point) (inv u.partner)

theorem reflected_row (p : Spine Q e f o) (t : ∀ x, Twin Q e f x (g x))
    (u : Flag Q e f) : SameRow Q (reflect p t u).point u.point :=
  (t u.partner).same p (u.matchPoint.reverse p)

theorem reflect_plane (p : Spine Q e f o) (t : ∀ x, Twin Q e f x (g x))
    (inv : ∀ x, g (g x)=x) :
    ∃ r : NativeIncidenceDiagram.Relabel (FlagPlane Q e f) (FlagPlane Q e f),
      (∀ u, r.send u=reflect p t u) ∧ (∀ u, r.send (r.send u)=u) ∧
      ∀ u, SameRow (FlagPlane Q e f) (r.send u) u := by
  have twice := reflect_twice p t inv
  have respects (u v : Flag Q e f) : FlagPlane Q e f u v ↔
      FlagPlane Q e f (reflect p t u) (reflect p t v) := by
    have a := reflected_row p t u
    have b := reflected_row p t v
    exact ⟨fun h => (a _).mpr (p.symmetric ((b _).mpr (p.symmetric h))),
      fun h => (a _).mp (p.symmetric ((b _).mp (p.symmetric h)))⟩
  exact ⟨⟨reflect p t,fun {x y} eq => (twice x).symm.trans
    ((congrArg (reflect p t) eq).trans (twice y)),fun u => ⟨_,twice u⟩,respects⟩,
    fun _ => rfl,twice,fun u v => reflected_row p t u v.point⟩

theorem fixed_iff (p : Spine Q e f o) (t : ∀ x, Twin Q e f x (g x))
    (inv : ∀ x, g (g x)=x) (u : Flag Q e f) :
    reflect p t u = u ↔ pairWith t u.point = u := by
  constructor
  · intro fix
    have eq := congrArg Flag.partner fix
    exact pair_eq _ _ rfl eq
  intro fix
  have step (x : X) : reflect p t (pairWith t x) = pairWith t x := pair_eq _ _ (inv x) rfl
  exact (congrArg (reflect p t) fix.symm).trans ((step _).trans fix)

theorem fixes_one (p : Spine Q e f o) (t : ∀ x, Twin Q e f x (g x))
    (inv : ∀ x, g (g x)=x) (x : X) :
    ∃ u : Flag Q e f, u.point=x ∧ reflect p t u=u ∧
      ∀ v : Flag Q e f, v.point=x → reflect p t v=v → v=u :=
  ⟨pairWith t x,rfl,(fixed_iff p t inv _).mpr rfl,
   fun v h a => ((fixed_iff p t inv v).mp a).symm.trans (congrArg (pairWith t) h)⟩

theorem fixes_all_iff (p : Spine Q e f o) (t : ∀ x, Twin Q e f x (g x))
    (inv : ∀ x, g (g x)=x) :
    (∀ u, reflect p t u = u) ↔ StableEquality X :=
  (show (∀ u, reflect p t u = u) ↔ ∀ u : Flag Q e f, pairWith t u.point=u from
    ⟨fun h u => (fixed_iff p t inv u).mp (h u),fun h u => (fixed_iff p t inv u).mpr (h u)⟩).trans
    (stable_iff_section p (pairWith t) (fun _ => rfl)).symm

#print axioms pairWith
#print axioms reflect
#print axioms pair_eq
#print axioms reflect_twice
#print axioms reflected_row
#print axioms reflect_plane
#print axioms fixed_iff
#print axioms fixes_one
#print axioms fixes_all_iff
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
