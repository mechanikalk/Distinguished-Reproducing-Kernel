import ContactNorm
import ContactStar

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

/- A two-state expression printer. Only the first two readings
   will be needed to test convergence. -/
theorem pulse (p : Spine Q e f o) (i : X) :
    ∃ U, Printed Q e i U ∧ U o o ∧ U e e ∧ ∀ n x, U n x → x=o ∨ x=e := by
  let read : Bool → Expr := fun b => if b then .unit else .zero
  let act : X → Bool → Bool → Prop := fun _ _ b => true=b
  let U := fun n x => ∃ b, Projective.RecGraph Q e false act n b ∧ (read b).Value Q e i x
  have init : Projective.RecGraph Q e false act o false := fun _ z _ => z o p.origin
  have step : Projective.RecGraph Q e false act e true := by
    have op := Seed.moves p.incidence p.moves
    have plus := op.commute p.origin (op.plus_zero (show Radial Q e e from .inl rfl) p.origin)
    exact fun R z next => next o e false true (z o p.origin)
      ((p.incidence.projective_plus p.moves _ _ _).mpr plus) rfl
  refine ⟨U,⟨Bool,false,fun _ => true,read,fun _ _ => Iff.rfl⟩,
    ⟨false,init,p.origin⟩,⟨true,step,rfl⟩,?_⟩
  rintro n x ⟨b,_,hb⟩
  cases b with
  | false => exact .inl (p.pin hb)
  | true => exact .inr hb

theorem mark_step (j : Mark Q e x) (s : Projective.plus Q e x e y) : Mark Q e y :=
  fun R z step => step _ _ (j R z step) s

theorem one_mark (p : Spine Q e f o) : Mark Q e e := by
  have op := Seed.moves p.incidence p.moves
  have plus := op.commute p.origin (op.plus_zero (show Radial Q e e from .inl rfl) p.origin)
  exact mark_step (x:=o) (fun _ z _ => z o p.origin)
    ((p.incidence.projective_plus p.moves _ _ _).mpr plus)

theorem one_positive (p : Spine Q e f o) (h : Mark Q e x) (nx : ¬ Origin Q x)
    (rx : Radial Q e x) : Positive Q e x :=
  ⟨e,x,⟨one_mark p,p.unit⟩,⟨h,nx⟩,
    (p.incidence.projective_times p.moves _ _ _).mpr (p.unit_left rx)⟩

theorem near_negative (p : Spine Q e f o) (ee : Q e e)
    (diff : Plus Q e f y a x) (sq : SquareNorm Q e a b) (neg : Plus Q e f e b o)
    (mj : Mark Q e j) (s : Projective.plus Q e j e k) : Flow.Near Q e x y k := by
  have op := Seed.moves p.incidence p.moves
  have rb := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  have mk := mark_step mj s
  obtain ⟨r,next⟩ := op.sum_exists p.origin s.2.2.1 (show Radial Q e e from .inl rfl)
  have mr := mark_step mk ((p.incidence.projective_plus p.moves _ _ _).mpr next)
  have pr := one_positive p mr (next_live p ee mk next) next.1
  obtain ⟨c,prod⟩ := p.product rb s.2.2.1
  have flip := op.commute p.origin (p.right_dist neg (p.unit_left s.2.2.1)
    prod (p.times_zero_left s.2.2.1))
  obtain ⟨_,total⟩ := op.sum_exists p.origin (product_axis prod) next.1
  have zero := op.commute p.origin (op.plus_zero (show Radial Q e e from .inl rfl) p.origin)
  have eq := p.plus_assoc flip next zero total
  exact ⟨_,_,_,_,(p.incidence.projective_plus p.moves _ _ _).mpr diff,sq,
    (p.incidence.projective_times p.moves _ _ _).mpr prod,pr,
    (p.incidence.projective_plus p.moves _ _ _).mpr (eq.symm ▸ total)⟩

theorem zero_star (p : Spine Q e f o) : Projective.star Q e o o := by
  have z := zero_axis (e:=e) p.origin
  refine ⟨z,z,fun w rw => ⟨fun k => (p.origin _ (p.symmetric k)).elim,?_⟩⟩
  rintro ⟨c,m,u,hu,h⟩
  have eq := p.incidence.rays.single ((p.incidence.projective_times p.moves _ _ _).mp m)
    (p.times_zero_right rw)
  subst c
  have op := Seed.moves p.incidence p.moves
  have bad := op.single p.origin ((p.incidence.projective_plus p.moves _ _ _).mp h)
    (op.plus_zero (.inl rfl) p.origin)
  exact (p.unit (bad ▸ hu)).elim

theorem same_near (p : Spine Q e f o) (rx : Radial Q e x)
    (rk : Radial Q e k) : Flow.Near Q e x x k := by
  have op := Seed.moves p.incidence p.moves
  have zero := zero_axis (e:=e) p.origin
  have sq : Flow.SquareNorm Q e o o :=
    ⟨o,zero_star p,
      (p.incidence.projective_times p.moves _ _ _).mpr (p.times_zero_left zero)⟩
  have step := op.commute p.origin (op.plus_zero (show Radial Q e e from .inl rfl) p.origin)
  exact ⟨o,o,o,e,(p.incidence.projective_plus p.moves _ _ _).mpr (op.plus_zero rx p.origin),
    sq,(p.incidence.projective_times p.moves _ _ _).mpr (p.times_zero_left rk),
    one_positive p (one_mark p) p.unit (.inl rfl),
    (p.incidence.projective_plus p.moves _ _ _).mpr step⟩

theorem binary_fast (p : Spine Q e f o) (ee : Q e e)
    (v : ∀ n x, U n x → x=o ∨ x=e) : FastGraph Q e U := by
  have op := Seed.moves p.incidence p.moves
  have one : Radial Q e e := .inl rfl
  have zero : Radial Q e o := zero_axis p.origin
  obtain ⟨a,neg⟩ := op.solve p.origin one zero
  obtain ⟨pos,n⟩ := unit_negative p ee neg
  intro j r s mj _ _ _ _ x y xr ys k step
  rcases v r x xr with rfl|rfl <;> rcases v s y ys with rfl|rfl
  · exact same_near p zero step.2.2.1
  · exact near_negative p ee neg n neg mj step
  · exact near_negative p ee (op.commute p.origin (op.plus_zero one p.origin)) pos neg mj step
  · exact same_near p one step.2.2.1

#print axioms pulse
#print axioms mark_step
#print axioms one_mark
#print axioms one_positive
#print axioms near_negative
#print axioms zero_star
#print axioms same_near
#print axioms binary_fast

end Contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
