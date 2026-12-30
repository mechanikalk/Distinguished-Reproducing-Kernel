import BIOrder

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
variable {K L : X → X → X → Prop}


variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {h g : X}

/-- Subtract the same row from the two diagonal entries before
    measuring the area. No trace or prescribed value occurs here. -/
def BIShift (Q : X → X → Prop) (e o : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (z s m : X) : Prop :=
  ∃ u h v g U H V G a b, C z z u h v g U H V G ∧ IntrinsicSum Q a s u ∧
    IntrinsicSum Q b s g ∧ Area Q e o a h v b m

/-- For the two measured columns, det(M - sI) + s tr(M) = det M + s². -/
theorem bi_polynomial (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (tr : IntrinsicSum Q u g c)
    (first : IntrinsicSum Q a s u) (last : IntrinsicSum Q b s g)
    (old : Area Q e o u h v g n) (new : Area Q e o a h v b m)
    (ss : am_mul Q e o s s x) (sc : am_mul Q e o s c y)
    (nx : IntrinsicSum Q n x r) : IntrinsicSum Q m y r := by
  obtain ⟨l,j,ug,vh,jn⟩ := old
  obtain ⟨_,_,ab,vh',jm⟩ := new
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have ra := ad_axis w ab
  obtain ⟨_,ag,_⟩ := am_total w ra g
  obtain ⟨_,sa,_⟩ := am_total w rs a
  obtain ⟨_,su,_⟩ := am_total w rs u
  obtain ⟨p,sg,_⟩ := am_total w rs g
  have row := ag_distrib w last ab (aq_comm w sa ra) ag
  have col := ad_right w grp first ag sg ug
  obtain ⟨k,xp⟩ := plus x p
  obtain ⟨d,lx⟩ := plus l x
  have left := az_rotate w col (an_swap w xp) lx
  have right := az_rotate w (ag_distrib w first sa ss su) xp (ag_distrib w tr su sg sc)
  have eq := az_rotate w row right left
  obtain ⟨t,my⟩ := plus m y
  have jt := az_rotate w ((ag_rows w (am_congr w vh' vh am_refl am_refl)
    am_refl am_refl).mp jm) my eq
  exact (ag_rows w am_refl am_refl (grp.cancel jt (az_rotate w jn nx lx) am_refl)).mp my

theorem bi_shift_total (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (seq : HVSequence Q e o i p C) (rz : Aligned Q e z) (rs : Aligned Q e s) :
    ∃ m, BIShift Q e o C z s m := by
  obtain ⟨u,h,v,g,U,H,V,G,path⟩ := hv_total w seq rz rz
  obtain ⟨_,_,ru,_,rv,_,_⟩ := hv_area w hi (hv_diagonal seq path)
  have onto := (an_group w).reversible.onto
  obtain ⟨a,sa⟩ := onto s u
  obtain ⟨b,sb⟩ := onto s g
  obtain ⟨l,ab,_⟩ := am_total w (az_diff_axis w rs ru sa) b
  obtain ⟨r,vh,_⟩ := am_total w rv h
  obtain ⟨m,rm⟩ := onto r l
  exact ⟨m,u,h,v,g,U,H,V,G,a,b,path,an_swap w sa,an_swap w sb,l,r,ab,vh,rm⟩

/-- Apply the comparison to every representative of a fixed order. -/
theorem bi_shift (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (seq : HVSequence Q e o i p C) (pn : NormAt Q e o p n)
    (rs : Aligned Q e s) (val : HVAt Q C z z c t)
    (ss : am_mul Q e o s s x) (sc : am_mul Q e o s c y)
    (nx : IntrinsicSum Q n x r) (read : BIShift Q e o C z s m) : IntrinsicSum Q m y r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,path,first,last,new⟩ := read
  obtain ⟨_,_,_,_,_,_,_,_,orig,add,_⟩ := val
  obtain ⟨uu,_,_,gg,_⟩ := hv_single w seq orig path
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pm,_,old,_⟩ := hv_area w hi (hv_diagonal seq path)
  exact bi_polynomial w rs ((ag_rows w uu gg am_refl).mp add) first last
    (bi_area_row w old (norm_unique w pm pn)) new ss sc nx

#print axioms BIShift
#print axioms bi_polynomial
#print axioms bi_shift_total
#print axioms bi_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
