import RHPrimeOrder
import RHSignedMinor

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
variable {g h f' f'' : X}

/-- On any input (u,h), interchanging consecutive norms b and c
    changes the first coordinate by d*h and the second by -z*(d*u),
    where b + d = c. The two sums avoid a subtraction convention. -/
theorem order_defect (w : rw_marked Q e o f M D P)
    (one : NormStep Q e o z b u h x j) (two : NormStep Q e o z c x j y k)
    (rev : NormStep Q e o z c u h v g) (last : NormStep Q e o z b v g t l)
    (delta : IntrinsicSum Q b d c) (dh : am_mul Q e o d h r)
    (du : am_mul Q e o d u s) (zs : am_mul Q e o z s a) :
    IntrinsicSum Q t r y ∧ IntrinsicSum Q k a l := by
  obtain ⟨_,_,zu,hj,bu,bx⟩ := one
  obtain ⟨_,_,zx,jk,cx,cy⟩ := two
  obtain ⟨_,U,zu',hg,cu,cv⟩ := rev
  obtain ⟨_,V,zv,gl,bv,bt⟩ := last
  have group := an_group w
  have gj := group.single ((ag_rows w am_refl (am_congr w zu' zu am_refl am_refl)
    am_refl).mp hg) hj
  have cv' := (ag_rows w am_refl gj am_refl).mp cv
  have jl := (ag_rows w gj am_refl am_refl).mp gl
  -- The first two steps from the common input have x + d*u = v.
  have inc := ad_right w group delta bu du cu
  have xs := an_swap w (az_rotate w (an_swap w inc) bx cv')
  have ka := defect_assoc w jk (ag_distrib w xs zx zs zv) jl
  -- Expand c*x and b*v around the common product b*(c*u).
  obtain ⟨_,bc,_⟩ := am_total w (ad_axis w bu) U
  obtain ⟨_,bj,_⟩ := am_total w (ad_axis w bu) j
  obtain ⟨_,cj,_⟩ := am_total w (ad_axis w cu) j
  obtain ⟨_,dj,_⟩ := am_total w (ad_axis w du) j
  have common := packet_commute w bu cu bc
  have gap := defect_assoc w (ag_distrib w cv' bc bj bv)
    (ad_right w group delta bj dj cj) (ag_distrib w bx common cj cx)
  -- Now d*j = d*h + z*(d*u). The last term accounts for k + a = l.
  have ra := ag_distrib w hj dh (packet_commute w zu du zs) dj
  obtain ⟨_,vr⟩ := group.reversible.toProbeSum.total V r
  have tail := az_rotate w (defect_assoc w vr ra gap) (an_swap w ka) cy
  exact ⟨an_swap w (az_rotate w (an_swap w vr) bt tail),ka⟩

/-- Advance both paths by the same norm. The second-coordinate change j
    satisfies a + j = z*r and the first-coordinate change is m*r + j. -/
theorem defect_next (w : rw_marked Q e o f M D P)
    (left : NormStep Q e o z m y k p f') (right : NormStep Q e o z m t l q f'')
    (tr : IntrinsicSum Q t r y) (ka : IntrinsicSum Q k a l)
    (zr : am_mul Q e o z r i) (mr : am_mul Q e o m r n) :
    ∃ j, IntrinsicSum Q a j i ∧ IntrinsicSum Q f'' j f' ∧
      ∃ v, IntrinsicSum Q n j v ∧ IntrinsicSum Q q v p := by
  obtain ⟨_,_,zy,kf,my,mp⟩ := left
  obtain ⟨Z,_,zt,lf,mt,mq⟩ := right
  have group := an_group w
  obtain ⟨j,aj⟩ := group.reversible.onto a i
  obtain ⟨_,za⟩ := group.reversible.toProbeSum.total Z a
  have step := defect_assoc w za aj (ag_distrib w tr zt zr zy)
  have fj := defect_assoc w (az_rotate w ka (an_swap w za) lf) step kf
  obtain ⟨v,nj⟩ := group.reversible.toProbeSum.total n j
  exact ⟨j,aj,fj,v,nj,raq_medial w (ag_distrib w tr mt mr my) fj mq nj mp⟩

#print axioms order_defect
#print axioms defect_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
