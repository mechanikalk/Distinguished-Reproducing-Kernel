import RHCutUnique

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

theorem cut_raise (w : rw_marked Q e o f M D P) (ab : WindowLe Q e o a b) (bc : ro_less Q e o b c) :
    ro_less Q e o a c := by
  obtain ⟨x,px,ax⟩ := ab
  obtain ⟨y,py,by'⟩ := bc
  obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  exact ⟨z,ro_rise w px py xy,az_rotate w ax xy by'⟩

theorem cut_translate (w : rw_marked Q e o f M D P) (ab : ro_less Q e o a b)
    (xa : IntrinsicSum Q x a y) (xb : IntrinsicSum Q x b z) :
    ro_less Q e o y z := by
  obtain ⟨d,pd,ad⟩ := ab
  exact ⟨d,pd,defect_assoc w xa ad xb⟩

/-- For m=n+1 and u=1/m the identity n(u+u²)+u²=1 gives
    u+u² < 1/n when n is positive. -/
theorem cut_drop (w : rw_marked Q e o f M D P) (pn : ro_positive Q e o n)
    (nm : IntrinsicSum Q n e m) (nr : am_mul Q e o n r e)
    (mu : am_mul Q e o m u e) (uu : am_mul Q e o u u h)
    (uh : IntrinsicSum Q u h v) : ro_less Q e o v r := by
  have group := an_group w
  have pu := cut_inverse w (ro_rise w pn.1 (ro_unit w) nm) mu
  have rn := ad_axis w nr
  obtain ⟨a,nu,_⟩ := am_total w rn u
  obtain ⟨b,nh,_⟩ := am_total w rn h
  obtain ⟨_,nv,_⟩ := am_total w rn v
  have au := ad_right w group nm nu am_one_left mu
  have bu := ad_right w group nm nh am_one_left
    (show am_mul Q e o m h u from by
      obtain ⟨_,mh,_⟩ := am_total w (ad_axis w mu) h
      exact am_move w mh am_refl am_refl (am_rev (am_assoc w mu uu am_one_left mh)))
  have ab := ag_distrib w uh nu nh nv
  exact (ro_dilate w pn nv nr).mpr ⟨h,ro_times w pu pu uu,defect_assoc w ab bu au⟩

/-- From the second summand on, both bases are strictly positive.
    This includes all orders of the moments. -/
theorem cut_positive (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (pn : ro_positive Q e o n)
    (nm : IntrinsicSum Q n e m) (read : K m m c) (term : CutWeight Q e o K k j c t) :
    ro_positive Q e o t := by
  have pm := ro_rise w pn.1 (ro_unit w) nm
  obtain ⟨u,v,a,b,g,h,mu,uv,uk,vj,ab,uu,hg⟩ := cut_decode w kval pm read term
  have pu := cut_inverse w pm mu
  obtain ⟨_,nu,_⟩ := am_total w (am_star_axis w (ro_self w pn.1)) u
  have vu := ad_right w (an_group w) nm nu am_one_left mu
  have pv := ro_pos_transfer w (ro_times w pn pu nu) ((an_group w).cancel (an_swap w vu) uv am_refl)
  exact ro_times w (ro_times w pu pu uu)
    (ro_times w (rpow_positive w pu uk) (rpow_positive w pv vj) ab) hg

#print axioms cut_raise
#print axioms cut_translate
#print axioms cut_drop
#print axioms cut_positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
