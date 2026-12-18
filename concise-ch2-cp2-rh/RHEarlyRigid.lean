import RHReadingBlank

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


/-- On the reference axis, the transverse reading is silent. A
    forward change fixing the blank fixes the transverse mark. Its
    contacts therefore distinguish any two different axial rows. -/
theorem early_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (oo : M o o)
    (ex : Aligned Q e x) (live : ¬ Origin Q x) (xy : M x y) : SameRow Q x y := by
  obtain ⟨v,fv⟩ := m.1 f
  have ne : ¬ Origin Q e := fun z => z e loop
  have fo : Same Q e f o := fun t et =>
    ⟨fun q => (hs_perp_line rot fe (rw_align et) q).elim,fun q => (zero t q).elim⟩
  have vo := m.2.1 ne fv oo fo
  have row := both f v ((frame_directional sym).mpr (fun t et =>
    (fo t et).trans (vo t et).symm)) ((frame_directional sym).mpr (m.2.2 fv))
  obtain ⟨_,_,p,px⟩ := (contact_reach sym loop run ex).resolve_left live
  have fx : sx_quiet Q f x := oc_quiet sym p px (fun t ft et =>
    rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))
  have ey := (cover y).resolve_left
    (fun ⟨t,ft,yt⟩ => fx t ft ((m.2.2 xy t ft).mpr yt))
  have ax := total_aligned_flip ((p.1.2.2 px y).mp (total_aligned_flip ey))
  rcases rw_line.mpr ax with same|apart
  · exact same
  have along : Aligned Q f x := by
    apply rw_align
    right
    rintro ⟨t,ft,xt⟩
    have nt : ¬ Origin Q t := fun z => z x (sym _ _ xt)
    have test := m.2.1 nt fv xy (rb_shift_meet sym ft xt)
    exact apart ⟨t,xt,(test t (.inl rfl)).mp ((row t).mp ft)⟩
  exact (rot.2 f e fe e (total_aligned_flip ((p.1.2.2 px f).mpr along)) loop).elim

/-- An axial hit supplies the one representative needed to compare
    the input to its image. Silence instead passes through the blank.
    Joint separation then fixes the entire row. -/
theorem early_rigid (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (oo : M o o) (xy : M x y) : SameRow Q x y := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have ne : ¬ Origin Q e := fun z => z e loop
  refine both x y ((frame_directional sym).mpr ?_) ((frame_directional sym).mpr (m.2.2 xy))
  rcases hs_axis_split sym rot fe zero (hs_closure_axes zero sym (repeat_closure sym loop run))
    off cover x with ⟨t,et,xt⟩|silent
  · obtain ⟨a,ea,xa⟩ := reading_hit sym loop run (frame_direction.mpr (rw_align et)) xt
    obtain ⟨b,ab⟩ := m.1 a
    have read := (frame_directional sym).mp xa
    have live : ¬ Origin Q a := fun z => z t ((read t et).mp xt)
    have row := early_axis sym loop zero rot fe run cover both m oo (frame_direction.mp ea) live ab
    have yb := m.2.1 ne xy ab read
    exact fun u eu => (read u eu).trans ((row u).trans (yb u eu).symm)
  have xo : Same Q e x o := fun t et =>
    ⟨fun q => (silent t et q).elim,fun q => (zero t q).elim⟩
  have yo := m.2.1 ne xy oo xo
  exact fun t et => (xo t et).trans (yo t et).symm

/-- If two forward changes carry the blank around a cycle, their
    composite fixes each row. No placement of the inputs is needed. -/
theorem early_cancel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (n : ContactForward Q f N)
    (oa : M o a) (ao : N a o) (xy : M x y) (yz : N y z) : SameRow Q x z := by
  refine early_rigid (M:=Chain M N) sym loop zero rot fe run cover both
    ⟨?_,?_,?_⟩ ⟨a,oa,ao⟩ ⟨y,xy,yz⟩
  · intro u
    obtain ⟨v,uv⟩ := m.1 u
    obtain ⟨w,vw⟩ := n.1 v
    exact ⟨w,v,uv,vw⟩
  · rintro _ _ _ _ _ nk ⟨_,p,q⟩ ⟨_,r,s⟩ same
    exact n.2.1 nk q s (m.2.1 nk p r same)
  rintro x y ⟨_,p,q⟩ t ft
  exact (m.2.2 p t ft).trans (n.2.2 q t ft)

#print axioms early_axis
#print axioms early_rigid
#print axioms early_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
