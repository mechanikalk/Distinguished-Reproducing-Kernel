import RHLiftRecovery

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


/-- Equal readings in the two directions allow the very same output.
    Reflecting (5) at that output gives the whole row immediately. -/
theorem lift_two_axes (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  obtain ⟨total,all⟩ := lift_equality.mp eq
  intro x y ex fx
  obtain ⟨u,d,de,df,xu,a,b,c,w,ea,xa,fb,ab,ce,bc,ew,wc,uw⟩ := total x
  have yu : LocalStep Q e f y u := ⟨d,de,df,fun t ft => (fx t ft).symm.trans (xu t ft),
    a,b,c,w,ea,fun t et => (ex t et).symm.trans (xa t et),fb,ab,ce,bc,ew,wc,uw⟩
  exact (Contact.whole Q x y).mpr fun k => (all k x y u u
    ⟨d,de,df,xu,a,b,c,w,ea,xa,fb,ab,ce,bc,ew,wc,uw⟩ yu).mpr (fun _ _ => Iff.rfl)

/-- Evaluation gives a total forward change before any readings at
    arbitrary cells or any positive crossing witnesses. -/
theorem lift_step (sym : ∀ x y, Q x y → Q y x) (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    ContactForward Q f (LocalStep Q e f) := by
  obtain ⟨total,all⟩ := lift_equality.mp eq
  refine ⟨total,?_,?_⟩
  · intro k x y u v _ xu yv h
    exact (frame_directional sym).mp ((all k x y u v xu yv).mp ((frame_directional sym).mpr h))
  rintro x u ⟨_,_,_,same,_⟩
  exact (frame_directional sym).mp same

/-- The second projection is the first projection viewed through
    the given perpendicular motion. -/
theorem lift_at_other (sym : ∀ x y, Q x y → Q y x) (rot : hs_perp_motion Q R) (fe : R f e)
    (project : ∀ x, ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a) :
    ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b := by
  intro x
  obtain ⟨y,xy⟩ := rot.1.left x
  obtain ⟨a,ea,ya⟩ := project y
  obtain ⟨b,ba⟩ := rot.1.right a
  exact ⟨b,frame_direction.mpr ((ir_aligned rot.1 fe ba).mpr (frame_direction.mp ea)),
    (frame_directional sym).mpr (hs_turn_same rot.1.flip fe xy ba ((frame_directional sym).mp ya))⟩

/-- Split by the transverse reading. If it is silent, projection
    onto the first axis already agrees on both and hence everywhere. -/
theorem lift_cover (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x := by
  have project := lift_at_mark eq
  have other := lift_at_other sym rot fe project
  intro x
  rcases lift_split ((rot.1.edge fe fe).mpr loop)
    (fun _ ft => lift_other sym loop run rot fe ft) other x with fx|⟨t,ft,xt⟩
  · obtain ⟨a,ea,xa⟩ := project x
    have fa : sx_quiet Q f a := by
      rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
      · exact fun t _ => z t
      exact oc_quiet sym p h (fun t ft et =>
        rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))
    have same : Same Q f a x := fun t ft =>
      ⟨fun q => (fa t ft q).elim,fun q => (fx t ft q).elim⟩
    have row := lift_two_axes eq a x (fun t et => (xa t et).symm) ((frame_directional sym).mpr same)
    exact .inr (am_along (frame_direction.mp ea) row)
  exact .inl (rw_hit sym (rw_line.mpr (frame_direction.mp ft)) xt)

/-- The blank and its step are both recovered. -/
theorem lift_blank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    ∃ o, Origin Q o ∧ LocalStep Q e f o e := by
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (lift_at_mark eq)
  obtain ⟨_,d,de,df,_⟩ := (lift_step sym eq).1 e
  exact ⟨o,zero,d,de,df,local_origin sym loop zero rot fe⟩

#print axioms lift_two_axes
#print axioms lift_step
#print axioms lift_at_other
#print axioms lift_cover
#print axioms lift_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
