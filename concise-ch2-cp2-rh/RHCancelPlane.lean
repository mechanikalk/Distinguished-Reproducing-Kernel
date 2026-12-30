import RHCancelColumn
import RHLocalSpan

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Invert the diagram at every output, including redundant names. -/
theorem cancel_right (onto : ∀ y, ∃ x, LocalStep Q e f x y)
    (one : ∀ x, ∃ y, N x y) (left : ∀ x y z, LocalStep Q e f x y → N y z → Contact.Row Q x z) :
    ∀ x y, LocalStep Q e f x y ↔ ∃ z, N y z ∧ Contact.Row Q z x := by
  intro x y
  constructor
  · intro xy
    obtain ⟨z,yz⟩ := one y
    exact ⟨z,yz,fun t => (left x y z xy yz t).symm⟩
  rintro ⟨z,yz,zx⟩
  obtain ⟨w,wy⟩ := onto y
  have wx : Contact.Row Q w x := fun t => (left w y z wy yz t).trans (zx t)
  exact step_input (fun t _ => wx t) (fun t _ => wx t) wy

/-- Two directions suffice and every single live direction fails.
    The two coefficients and the inverse are constructed on these rows. -/
theorem cancel_plane (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) :
    ∃ o f, Origin Q o ∧ Q f f ∧
    (∀ k, ¬ Origin Q k → ∃ u, ¬ Origin Q u ∧ Contact.Agree Q k u o ∧ ¬ Contact.Row Q u o) ∧
    (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
    (∃ N, StepForward Q e f N ∧ N e o ∧
      (∀ x y z, LocalStep Q e f x y → N y z → Contact.Row Q x z) ∧ (∀ x y, LocalStep Q e f x y ↔ ∃ z, N y z ∧ Contact.Row Q z x)) ∧
    ∀ x, ∃ a b u v z, RawRead Q e e x a ∧ RawRead Q e f x b ∧
      am_mul Q e o a e u ∧ am_mul Q e o b f v ∧ IntrinsicSum Q u v z ∧
      Contact.Row Q z x ∧
      (∀ i j, RawRead Q e e x i → RawRead Q e f x j → Contact.Row Q a i ∧ Contact.Row Q b j) := by
  obtain ⟨sym,loop,roots,f,ff,total,ax,one,back⟩ := geo
  obtain ⟨run,o,zero⟩ := cancel_start sym loop ff roots total one back
  have column := cancel_diagonal (e:=e) sym zero point
  obtain ⟨fe,both,⟨N,g,eo,left⟩,_,eq⟩ := cancel_recover sym loop ff total ax one back run zero column
  have flow := cancel_global sym loop run zero ff fe one back eq
  obtain ⟨rot,across⟩ := blank_motion sym loop ff roots eq ((blank_flow sym).mpr flow)
  have whole := lift_whole sym loop run rot across eq
  have cover := lift_cover sym loop run rot across eq
  have oe := step_unit loop zero sym total fe
  have slide := local_slide sym loop zero rot across whole cover (lift_step sym eq) oe
  have onto (y : X) : ∃ x, LocalStep Q e f x y := by
    obtain ⟨x,u,xu,uy⟩ := slide.toParallel.onto y
    exact ⟨x,step_output xu uy⟩
  exact ⟨o,f,zero,ff,fun _ => local_one_misses sym zero rot,both,
    ⟨N,g,eo,left,cancel_right onto g.1 left⟩,
    local_span sym loop zero rot across whole cover both slide ⟨e,oe,am_refl⟩⟩

#print axioms cancel_right
#print axioms cancel_plane
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
