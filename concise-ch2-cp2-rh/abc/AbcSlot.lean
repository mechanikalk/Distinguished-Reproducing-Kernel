import AbcDigitLaw

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b h k r t x y z : X}

/-- Appending h gives y = kx + h. If r = x + 1 + i, the gap
    from y to kr is the positive complement of h in k plus ki. -/
theorem abc_append (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hx : rc_count Q e o x) (hh : rc_count Q e o h)
    (xr : Smaller Q e o x r) (lh : Smaller Q e o h k) (kr : am_mul Q e o k r t) :
    ∃ y, rc_count Q e o y ∧ CountDivision Q e o k y x h ∧ Smaller Q e o y t := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,hp,kx⟩ := cd_mul w hk hx
  obtain ⟨y,ph⟩ := plus p h
  refine ⟨y,count_add w hp hh ph,⟨hx,hh,lh,p,kx,ph⟩,?_⟩
  obtain ⟨a,ha,na,ha'⟩ := lh
  obtain ⟨d,hd,nd,xd⟩ := xr
  obtain ⟨i,hi,ie⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨m,hm,ki⟩ := cd_mul w hk hi
  obtain ⟨n,_,kd⟩ := cd_mul w hk hd
  have km := ag_distrib w (an_swap w ie) (am_one_right w (cd_axis w hk)) ki kd
  have pn := ag_distrib w xd kx kd kr
  obtain ⟨s,as'⟩ := plus a m
  have hs := az_rotate w ha' as' km
  have sy := az_rotate w (an_swap w hs) (an_swap w ph) (an_swap w pn)
  refine ⟨s,count_add w ha hm as',?_,an_swap w sy⟩
  intro so
  exact na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hm)
    ((ag_rows w am_refl am_refl so).mp as')).1

/-- The row of the code determines both the preceding row and the digit. -/
theorem abc_decode (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (d1 : CountDivision Q e o k y x h)
    (d2 : CountDivision Q e o k z a b) (yz : SameRow Q y z) :
    SameRow Q x a ∧ SameRow Q h b := by
  obtain ⟨hx,hh,lh,p,kx,ph⟩ := d1
  have dz : CountDivision Q e o k z x h :=
    ⟨hx,hh,lh,p,kx,(ag_rows w am_refl am_refl yz).mp ph⟩
  exact residue_unique w hk dz d2

#print axioms abc_append
#print axioms abc_decode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
