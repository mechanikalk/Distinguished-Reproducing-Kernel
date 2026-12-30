import RHEarlyConjSquare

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


/-- At a point contacting e, any live point on the same line has
    a contact along e. Pull that contact back to the unit to find a
    paired change carrying x to the point, up to its row. -/
theorem early_line_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xe : Q x e) (xt : Aligned Q x t) (live : ¬ Origin Q t) :
    ∃ U V, sc_pair Q U V ∧ U x t := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun u eu => hs_perp_line rot fe (rw_align eu))
  have axes : ∀ {v}, Aligned Q e v → SameRow Q o v ∨ ∃ L J, pmv_pair Q L J ∧ L e v :=
    fun hv => hs_closure_axes zero sym (repeat_closure sym loop run) hv
  rcases hs_axis_split sym rot fe zero axes off cover t with ⟨k,ek,tk⟩|quiet
  · obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (rw_align ek)).resolve_left
      (fun z => z t (sym _ _ tk))
    obtain ⟨y,yt⟩ := p.2.1.2.1 t
    have ye := (p.2.2 h yt).mpr (sym _ _ tk)
    have along := (p.2.1.2.2 yt x).mpr xt
    have xy := ge_touch along xe (sym _ _ ye)
    obtain ⟨z,xz⟩ := p.2.1.1 x
    have q := sc_swap sym p
    obtain ⟨_,r,sat⟩ := ge_saturate q
    exact ⟨_,_,r,sat _ _ _ xz (rw_pair_congr q xz yt xy)⟩
  obtain ⟨u,ut⟩ := rot.1.right t
  have fu := rr_quiet rot.1.flip fe ut quiet
  have eu := (cover u).resolve_left (fun ⟨v,fv,uv⟩ => fu v fv uv)
  obtain ⟨U,_,p,h⟩ := (contact_reach sym loop run eu).resolve_left
    (fun z => live ((rot.1.origin ut).mp z))
  obtain ⟨d,ed⟩ := rot.1.left e
  have move : ir_push R U d t := ⟨e,u,ed,ut,h⟩
  have xd := ((ir_pair rot.1 p).1.2.2 move x).mpr xt
  exact (hs_perp_line rot ed (total_aligned_flip xd) (sym _ _ xe)).elim

/-- On a unit contact, a blank diagonal report means that the
    entire line is silent. This conclusion needs no placement. -/
theorem early_diag_silent (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xe : Q x e) (read : RawRead Q e x x o) : Same Q x x o := by
  intro t xt
  refine ⟨?_,fun q => (zero t q).elim⟩
  intro q
  obtain ⟨_,_,p,h⟩ := early_line_motion sym loop zero rot fe run cover xe (rw_align xt)
    (fun z => z x (sym _ _ q))
  obtain ⟨j,ej⟩ := p.1.1 e
  have jo := (read.2.1 _ _ (repeat_paired.mpr p) t j h ej).mp (sym _ _ q)
  exact (zero j (sym _ _ jo)).elim

#print axioms early_line_motion
#print axioms early_diag_silent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
