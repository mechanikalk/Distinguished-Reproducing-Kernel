import ContactEncode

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
variable {B : X → X → X} {d g k s : X}

namespace ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

universe w
variable {π : Y → X} {ae ai : Y} {W' : Y → Y → Prop}
variable (lft : Polar.Lift Q e π) (sp : Spine Q e f o) (ea : π ae=e)
include lft sp ea

theorem lift_step_iff (m n : Y) :
    Projective.plus (Pull Q π) ae m ae n ↔ Projective.plus Q e (π m) e (π n) := by
  obtain ⟨_,fb⟩ := lft.onto f
  obtain ⟨_,oc⟩ := lft.onto o
  exact (lft.projective_plus sp ea fb oc).trans (by rw [ea])

/- Induction in the reverse direction constructs the mark at every
   representative, so the proof needs no chosen section of the lift. -/
theorem lift_mark_iff (n : Y) : Mark (Pull Q π) ae n ↔ Mark Q e (π n) := by
  constructor
  · intro g
    exact g (fun m => Mark Q e (π m)) (fun _ z => .zero ((lft.origin _).mp z))
      (fun _ _ prev step => prev.step ((lift_step_iff lft sp ea _ _).mp step))
  intro g
  refine g (fun x => ∀ k, π k=x → Mark (Pull Q π) ae k) ?_ ?_ n rfl
  · rintro _ z k rfl
    exact .zero ((lft.origin k).mpr z)
  rintro x _ prev step k rfl
  obtain ⟨m,rfl⟩ := lft.onto x
  exact (prev m rfl).step ((lift_step_iff lft sp ea m k).mpr step)

theorem lift_rec_iff {Z : Sort w} (init : Z) (step : X → Z → Z → Prop) (n : Y) (z : Z) :
    Projective.RecGraph (Pull Q π) ae init (fun k => step (π k)) n z ↔
    Projective.RecGraph Q e init step (π n) z := by
  constructor
  · intro g
    exact g (fun m a => Projective.RecGraph Q e init step (π m) a)
      (fun _ ho => .zero ((lft.origin _).mp ho))
      (fun _ _ _ _ prev add move => prev.next ((lift_step_iff lft sp ea _ _).mp add) move)
  intro g
  refine g (fun x a => ∀ k, π k=x →
    Projective.RecGraph (Pull Q π) ae init (fun j => step (π j)) k a) ?_ ?_ n rfl
  · rintro _ ho k rfl
    exact .zero ((lft.origin k).mpr ho)
  rintro x _ _ _ prev add move k rfl
  obtain ⟨m,rfl⟩ := lft.onto x
  exact (prev m rfl).next ((lift_step_iff lft sp ea m k).mpr add) move

/- Both planes run the same state transition and print the same words. -/
theorem lift_program_iff (ri : Radial Q e (π ai)) {Z : Type} (init : Z)
    (next : Z → Z) (read : Z → Expr) (n x : Y) :
    (∃ z, Projective.RecGraph (Pull Q π) ae init (fun _ a b => next a=b) n z ∧
      (read z).Value (Pull Q π) ae ai x) ↔
    ∃ z, Projective.RecGraph Q e init (fun _ a b => next a=b) (π n) z ∧
      (read z).Value Q e (π ai) (π x) := by
  obtain ⟨_,fb⟩ := lft.onto f
  obtain ⟨_,oc⟩ := lft.onto o
  exact exists_congr fun z => and_congr (lift_rec_iff lft sp ea init (fun _ a b => next a=b) n z)
    (lift_expr_iff lft sp ea fb oc ri (read z) x)

theorem lift_printed (ri : Radial Q e (π ai)) (pr : Flow.Printed Q e (π ai) U) :
    Flow.Printed (Pull Q π) ae ai (Pull U π) := by
  obtain ⟨Z,init,next,read,run⟩ := pr
  exact ⟨Z,init,next,read,fun n x => (run (π n) (π x)).trans
    (lift_program_iff lft sp ea ri init next read n x).symm⟩

theorem descend_printed (ri : Radial Q e (π ai))
    (pr : Flow.Printed (Pull Q π) ae ai W') :
    ∃ U, Flow.Printed Q e (π ai) U ∧ ∀ n x, W' n x ↔ U (π n) (π x) := by
  obtain ⟨Z,init,next,read,run⟩ := pr
  let U := fun n x => ∃ z, Projective.RecGraph Q e init (fun _ a b => next a=b) n z ∧
    (read z).Value Q e (π ai) x
  exact ⟨U,⟨Z,init,next,read,fun _ _ => Iff.rfl⟩,fun n x => (run n x).trans
    (lift_program_iff lft sp ea ri init next read n x)⟩

/- An actual emitter descends by applying the projection to each output.
   At a projected value the emitter itself supplies the representative. -/
theorem descend_live (same : ∀ n x, W' n x ↔ U (π n) (π x))
    (live : Basis.Live (Pull Q π) ae W') : Basis.Live Q e U := by
  obtain ⟨Z,init,next,emit,run⟩ := live
  refine ⟨Z,init,next,fun z => π (emit z),?_⟩
  intro n mn x
  obtain ⟨k,rfl⟩ := lft.onto n
  have mk := (lift_mark_iff lft sp ea k).mpr mn
  have pathEquiv := lift_rec_iff lft sp ea init (fun _ a b => next a=b) k
  constructor
  · intro ux
    obtain ⟨y,rfl⟩ := lft.onto x
    obtain ⟨z,path,out⟩ := (run k mk y).mp ((same k y).mpr ux)
    exact ⟨z,(pathEquiv z).mp path,congrArg π out⟩
  rintro ⟨z,path,out⟩
  exact out ▸ (same k (emit z)).mp ((run k mk _).mpr ⟨z,(pathEquiv z).mpr path,rfl⟩)

theorem descend_printed_live (ri : Radial Q e (π ai))
    (pr : Flow.Printed (Pull Q π) ae ai W') (live : Basis.Live (Pull Q π) ae W') :
    ∃ U, Flow.Printed Q e (π ai) U ∧ Basis.Live Q e U ∧
      ∀ n x, W' n x ↔ U (π n) (π x) := by
  obtain ⟨U,base,same⟩ := descend_printed lft sp ea ri pr
  exact ⟨U,base,descend_live lft sp ea same live,same⟩

#print axioms lift_step_iff
#print axioms lift_mark_iff
#print axioms lift_rec_iff
#print axioms lift_program_iff
#print axioms lift_printed
#print axioms descend_printed
#print axioms descend_live
#print axioms descend_printed_live
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
