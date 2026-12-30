import RHEarlySlide
import RHContactSeed

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Following a forward change by the inverse slide fixes the blank
    if the two changes start there with the same image. -/
theorem early_coincide (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (ma : M o a) (n : Slide Q f N) (na : N o a)
    (mx : M x u) (nx : N x v) : SameRow Q u v := by
  obtain ⟨b,bu⟩ := n.toParallel.onto u
  have rev := parallel_reverse n.toParallel
  have back : ContactForward Q f (fun x y => N y x) :=
    ⟨rev.total,fun nk h g => (rev.compare nk h g).mp,fun h t ft => (n.along h t ft).symm⟩
  have xb := early_cancel sym loop zero rot fe run cover both m back ma na mx bu
  exact pmx_row sym (pmx_of n.toParallel) bu nx (am_rev xb)

/-- A slide in the given direction is fixed on rows by its value
    on the blank. That value can be any common output. -/
theorem early_slides (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : Slide Q f M) (ma : M o a) (n : Slide Q f N) (na : N o a)
    (mx : M x u) (nx : N x v) : SameRow Q u v :=
  early_coincide sym loop zero rot fe run cover both
    ⟨m.toParallel.total,fun nk h g => (m.toParallel.compare nk h g).mp,m.along⟩ ma n na mx nx

/-- For changes specified by their contact at the transverse mark,
    the common image of the blank is itself forced. -/
theorem early_unique (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e)
    (n : ContactForward Q f N) (fz : N f z) (ze : Q z e)
    (mx : M x u) (nx : N x v) : SameRow Q u v := by
  obtain ⟨i,oi⟩ := m.1 o
  obtain ⟨j,oj⟩ := n.1 o
  have me : ∃ r, M o r ∧ SameRow Q r e :=
    ⟨i,oi,contact_land sym loop zero rot fe both m fy ye oi⟩
  have ne : ∃ r, N o r ∧ SameRow Q r e :=
    ⟨j,oj,contact_land sym loop zero rot fe both n fz ze oj⟩
  have slide := early_slide sym loop zero rot fe run cover both (contact_saturate n) ne
  exact early_coincide sym loop zero rot fe run cover both (contact_saturate m) me
    slide ⟨e,ne,am_refl⟩ ⟨u,mx,am_refl⟩ ⟨v,⟨v,nx,am_refl⟩,am_refl⟩

#print axioms early_coincide
#print axioms early_slides
#print axioms early_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
