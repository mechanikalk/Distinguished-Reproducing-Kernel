import ContactPulse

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

namespace Contact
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

/- Multiplication on the left by a mark is repeated addition.
   This needs no interchange of scalar factors. -/
theorem scale_square (p : Spine Q e f o) (ee : Q e e) (m : Mark Q e k)
    (sq : SquareValue Q e f x) (mul : Times Q e f k x y) : SquareValue Q e f y := by
  have rx := (product_axes mul).2
  apply m (fun t => ∀ z, Times Q e f t x z → SquareValue Q e f z) _ _ y mul
  · intro u hu z uz
    have eq := p.pin hu
    subst u
    exact p.incidence.rays.single (p.times_zero_left rx) uz ▸
      positive_marks p ee (x:=o) (fun _ init _ => init o p.origin)
  intro a b ih step z bz
  obtain ⟨v,av⟩ := p.product step.1 rx
  have s := (p.incidence.projective_plus p.moves _ _ _).mp step
  exact square_add p ee (ih v av) sq (p.right_dist s av (p.unit_left rx) bz)

theorem no_radius (p : Spine Q e f o) (ee : Q e e) (mk : Mark Q e k)
    (inv : Projective.inverse Q e k r) (sq : SquareValue Q e f x)
    (neg : Plus Q e f x r o) : False := by
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).1
  obtain ⟨a,mul⟩ := p.product inv.1 rx
  obtain ⟨_,_,adj,prod⟩ := scale_square p ee mk sq mul
  have sum := p.left_dist neg mul ((p.incidence.projective_times p.moves _ _ _).mp inv)
    (p.times_zero_right inv.1)
  exact p.unit (anisotropic p adj (adjoint_unit p) prod (p.unit_left (.inl rfl)) sum p.origin).2

/- On this branch the second alternative in the definition of a
   ball is impossible at every prescribed sample radius. -/
theorem discrete (p : Spine Q e f o) (ee : Q e e) (mj : Mark Q e j)
    (rad : Continuity.Radius Q e j r) (ball : Flow.Ball Q e x y r) : x=y := by
  rcases ball with eq|⟨_,_,_,_,_,s,t,l⟩
  · exact eq
  obtain ⟨_,step,inv⟩ := rad
  obtain ⟨_,a,na⟩ := negative_square p ee s
  obtain ⟨_,b,nb⟩ := negative_square p ee t
  have op := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  obtain ⟨_,sum⟩ := op.sum_exists p.origin ((add _ _ _).mpr na).1 ((add _ _ _).mpr nb).1
  have z := op.plus_zero (zero_axis (e:=e) p.origin) p.origin
  have opp := p.plus_medial sum ((add _ _ _).mp l) na nb z
  exact (no_radius p ee (mark_step mj step) inv (square_add p ee a b sum) opp).elim

theorem constant_hit (p : Spine Q e f o) (ee : Q e e) (hit : Intersects Q e U z)
    (mj : Mark Q e j) (sample : U j x) : x=z := by
  obtain ⟨_,_,r,b,c⟩ := hit j mj x sample
  exact (discrete p ee mj r b).trans (discrete p ee mj r c)

theorem failure (p : Spine Q e f o) (ee : Q e e) (i : X) :
    ∃ U, Printed Q e i U ∧ FastGraph Q e U ∧ U o o ∧ U e e ∧
      (∀ n x, U n x → x=o ∨ x=e) ∧ ¬ ∃ z, Intersects Q e U z := by
  obtain ⟨U,pr,zero,one,two⟩ := pulse p i
  refine ⟨U,pr,binary_fast p ee two,zero,one,two,?_⟩
  rintro ⟨z,h⟩
  have a := constant_hit p ee h (j:=o) (fun _ init _ => init o p.origin) zero
  have b := constant_hit p ee h (one_mark p) one
  exact p.unit (a.trans b.symm ▸ p.origin)

#print axioms scale_square
#print axioms no_radius
#print axioms discrete
#print axioms constant_hit
#print axioms failure

end Contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
