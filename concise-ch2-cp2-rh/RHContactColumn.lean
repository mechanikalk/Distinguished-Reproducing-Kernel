import RHContactReading
import RHContactPole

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


/-- The evaluation reads out an actual point of the direction in (4).
    No assumption of projectability or transverse coverage is used. -/
theorem contact_project (fixed : ∀ x y z, RecoverSecond L x y z ↔ L x y z)
    (single : ∀ {x y u v}, L x y u → L x y v → SameRow (Links L) u v)
    (unit : hs_unit L e) (loop : Links L e e)
    (rot : hs_perp_motion (Links L) R) (fe : R f e) (run : Contact.Reproduce (Links L) e)
    (both : ∀ x y, Contact.Agree (Links L) e x y → Contact.Agree (Links L) f x y → Contact.Row (Links L) x y)
    (entry : L x e z) : ∃ a, Aligned (Links L) e a ∧ Same (Links L) e x a := by
  obtain ⟨o,zo⟩ := contact_blank fixed single rot loop
  obtain ⟨i,ui,r,full,a,_,_,value,_⟩ := (fixed _ _ _).mpr entry
  have ie := contact_name fixed single unit loop ui
  have zr := (contact_full contact_sym zo rot).mp full
  have read := contact_read contact_sym loop zr run ie value
  have ae := read e (.inl (fun _ => Iff.rfl))
  refine ⟨a,?_,(frame_directional contact_sym).mp read⟩
  rcases contact_decide fixed single unit loop rot fe run both entry with hit|miss
  · have quiet := contact_silent contact_sym loop zo rot fe run ie value.1
    exact am_along am_unit (am_rev (contact_equal contact_sym loop rot fe both quiet (ae.mp hit)))
  apply rw_align
  right
  rintro ⟨t,et,at'⟩
  have eq := (frame_directional contact_sym).mpr
    (rb_shift_meet contact_sym (contact_sym _ _ et) loop)
  have same : Contact.Agree (Links L) i t e := fun u iu =>
    eq u (frame_direction.mpr (total_aligned_flip
      (am_along (total_aligned_flip (frame_direction.mp iu)) ie)))
  have incl := value.1.resolve_left (fun h => (contact_full contact_sym zo rot).mp h t at')
  have ea := (incl t e same a (.inl (fun _ => Iff.rfl))).mp (contact_sym _ _ at')
  exact miss (ae.mpr (contact_sym _ _ ea))

/-- Reading the unit column after the perpendicular motion decides
    the transverse branch. A silent row is recognized by the two
    readings together. -/
theorem contact_cover (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e) (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (read : ∀ x, ∃ a, Aligned Q e a ∧ Same Q e x a)
    (x : X) : (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x := by
  obtain ⟨y,xy⟩ := rot.1.left x
  obtain ⟨a,ea,ya⟩ := read y
  rcases contact_reach sym loop run ea with blank|⟨H,G,p,h⟩
  · have fx := rr_quiet rot.1.flip fe xy (show sx_quiet Q e y from
      fun t et yt => blank t ((ya t et).mp yt))
    obtain ⟨b,eb,xb⟩ := read x
    have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
    have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
    have fb := hs_axis_quiet sym rot fe zero
      (hs_closure_axes zero sym (repeat_closure sym loop run)) off eb
    have row := contact_both sym both ((frame_directional sym).mpr xb) fx fb
    exact .inr (am_along eb (am_rev row))
  obtain ⟨u,eu⟩ := p.2.1.1 e
  have along := (p.2.1.2.2 eu e).mp am_unit
  have yu := ((rw_same sym).mpr ya u (rw_line.mpr along)).mpr ((p.2.2 h eu).mp loop)
  obtain ⟨t,tu⟩ := rot.1.right u
  exact .inl (rw_hit sym (rw_line.mpr ((ir_aligned rot.1 fe tu).mpr along))
    ((rot.1.edge xy tu).mpr yu))

#print axioms contact_project
#print axioms contact_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
