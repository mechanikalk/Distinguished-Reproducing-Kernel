import RHEarlyAdd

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

/-- The available displacements lie on the reference axis. -/
theorem axis_sum_axis (zero : Origin Q o)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) (h : AxisSum Q f o a x u) :
    Aligned Q e a := by
  obtain ⟨_,m,oa,_⟩ := h
  exact (cover a).resolve_left (fun ⟨t,ft,at'⟩ => zero t ((m.along oa t ft).mpr at'))

theorem axis_sum_closed (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (h : AxisSum Q f o a x u) (ex : Aligned Q e x) : Aligned Q e u := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have quiet := hs_axis_quiet sym rot fe zero
    (fun al => hs_closure_axes zero sym (repeat_closure sym loop run) al) off ex
  obtain ⟨_,m,_,xu⟩ := h
  exact (cover u).resolve_left (fun ⟨t,ft,ut⟩ => quiet t ft ((m.along xu t ft).mpr ut))

/-- Conjugate the unit slide by a paired change taking the mark to
    the requested displacement. -/
theorem axis_sum_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (run : Contact.Reproduce Q e) (slide : Slide Q f T) (oe : T o e)
    (ea : Aligned Q e a) (x : X) : ∃ u, AxisSum Q f o a x u := by
  rcases contact_reach sym loop run ea with blank|⟨_,_,p,ha⟩
  · have oa : SameRow Q o a := fun t => ⟨fun h => (zero t h).elim,fun h => (blank t h).elim⟩
    exact ⟨x,axis_sum_move sym (axis_sum_left o f x) oa am_refl am_refl⟩
  obtain ⟨y,yx⟩ := p.1.2.1 x
  obtain ⟨z,yz⟩ := slide.toParallel.total y
  obtain ⟨u,zu⟩ := p.1.1 z
  have h : AxisSum Q f o e y z := ⟨T,slide,oe,yz⟩
  exact ⟨u,axis_sum_pair sym zero p h ha yx zu⟩

theorem axis_sum_single (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ab : AxisSum Q f o a x u) (ac : AxisSum Q f o a x v) : SameRow Q u v := by
  obtain ⟨_,m,ma,mx⟩ := ab
  obtain ⟨_,n,na,nx⟩ := ac
  exact early_slides sym loop zero rot fe run cover both m ma n na mx nx

/-- Composing two slides proves the associative law, even on an
    input outside the reference direction. -/
theorem axis_sum_join (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ab : AxisSum Q f o a b c) (bx : AxisSum Q f o b x y) (ay : AxisSum Q f o a y z) :
    AxisSum Q f o c x z := by
  obtain ⟨_,m,ma,bc⟩ := ab
  obtain ⟨_,n,nb,xy⟩ := bx
  obtain ⟨u,yu⟩ := m.toParallel.total y
  have uz := axis_sum_single sym loop zero rot fe run cover both ⟨_,m,ma,yu⟩ ay
  exact ⟨_,axis_slide_chain n (axis_slide_sat m),⟨b,nb,c,bc,am_refl⟩,y,xy,u,yu,uz⟩

theorem axis_sum_assoc (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ab : AxisSum Q f o a b c) (bx : AxisSum Q f o b x y) (ay : AxisSum Q f o a y z)
    (cx : AxisSum Q f o c x u) : SameRow Q z u :=
  axis_sum_single sym loop zero rot fe run cover both
    (axis_sum_join sym loop zero rot fe run cover both ab bx ay) cx

/-- Two displacements that cancel the same input agree. -/
theorem axis_sum_cancel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ax : AxisSum Q f o a x o) (bx : AxisSum Q f o b x o) : SameRow Q a b := by
  obtain ⟨_,m,ma,xo⟩ := ax
  obtain ⟨_,n,nb,yo⟩ := bx
  obtain ⟨v,va⟩ := n.toParallel.onto a
  have ov := early_slides sym loop zero rot fe run cover both
    (axis_slide_back m) xo (axis_slide_back n) yo ma va
  exact pmx_row sym (pmx_of n.toParallel) va nb (am_rev ov)

theorem axis_sum_reverse (h : AxisSum Q f o a x u) :
    ∃ d, AxisSum Q f o a d o ∧ AxisSum Q f o d a o ∧ AxisSum Q f o d u x := by
  obtain ⟨_,m,ma,xu⟩ := h
  obtain ⟨d,do'⟩ := m.toParallel.onto o
  exact ⟨d,⟨_,m,ma,do'⟩,⟨_,axis_slide_back m,do',ma⟩,_,axis_slide_back m,do',xu⟩

#print axioms axis_sum_axis
#print axioms axis_sum_closed
#print axioms axis_sum_total
#print axioms axis_sum_single
#print axioms axis_sum_join
#print axioms axis_sum_assoc
#print axioms axis_sum_cancel
#print axioms axis_sum_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
