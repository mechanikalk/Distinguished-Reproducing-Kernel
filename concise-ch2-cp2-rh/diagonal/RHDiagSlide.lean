import RHDiagReverse
import RHEarlyAddLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A change preserving comparisons at live directions is enough
    for the forward test restricted to the unit column. -/
theorem diag_forward (h : ContactForward Q f M) : StepForward Q e f M :=
  ⟨h.1,fun ke _ xu av => h.2.1 (fun z => z e ke) xu av,h.2.2⟩

/-- Inverting at the blank supplies predecessors everywhere. -/
theorem diag_slide (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (en : Contact.A Q e n) (no : LocalStep Q e f n o) : Slide Q f (LocalStep Q e f) := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have run := echo_run sym p ee fe
  have h := (spin_quiet sym).mpr fe
  have both := lift_two_axes eq
  have m := diag_forward (e:=e) (lift_step sym eq)
  obtain ⟨N,g,_,left⟩ := cancel_left sym ee run zero m h both en no
  obtain ⟨w,ow⟩ := g.1 o
  have wo := step_input (fun t _ => left n o w no ow t) (fun t _ => left n o w no ow t) no
  refine ⟨⟨m.1,?_,?_⟩,m.2.2⟩
  · intro y
    obtain ⟨x,yx⟩ := g.1 y
    obtain ⟨z,xz⟩ := m.1 x
    have yz := cancel_identity sym ee run zero m.1 both (fun _ => cancel_axis sym ee run m.1 both h)
      (cancel_then g m) ⟨w,ow,wo⟩ ⟨x,yx,xz⟩
    exact ⟨x,step_output xz (fun t => (yz t).symm)⟩
  intro k x y u v _ xu yv
  exact (frame_directional sym).symm.trans (((lift_equality.mp eq).2 k x y u v xu yv).trans
    (frame_directional sym))

/-- Rigidity of a displacement with specified value at the blank,
    without a perpendicular action or any commutative law. -/
theorem diag_single (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (ab : AxisSum Q f o a x u) (ac : AxisSum Q f o a x v) : SameRow Q u v := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have run := echo_run sym p ee fe
  have h := (spin_quiet sym).mpr fe
  have both := lift_two_axes eq
  have total := (lift_equality.mp eq).1
  obtain ⟨M,m,ma,mx⟩ := ab
  obtain ⟨N,n,na,nx⟩ := ac
  obtain ⟨b,bu⟩ := n.toParallel.onto u
  have s := axis_slide_chain m (axis_slide_back n)
  have g := diag_forward (Q:=Q) (e:=e) (f:=f) (M:=fun x z => ∃ y, M x y ∧ N z y)
    ⟨s.toParallel.total,fun nk h l => (s.toParallel.compare nk h l).mp,s.along⟩
  have xb := cancel_identity sym ee run zero total both
    (fun _ => cancel_axis sym ee run total both h) g ⟨a,ma,na⟩ ⟨u,mx,bu⟩
  exact pmx_row sym (pmx_of n.toParallel) bu nx (am_rev xb)

#print axioms diag_forward
#print axioms diag_slide
#print axioms diag_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
