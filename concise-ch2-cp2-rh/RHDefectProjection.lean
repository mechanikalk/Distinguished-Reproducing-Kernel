import RHOrthogonal
import RHDeletionSkew
import RHPlaneGap
import RHScalarNorm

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
variable {A B C E F G H I J S T U V W Y Z : X}

/-- In the compact face the root vector (v,u*) pairs with (1,−1) to give
    g = v−u*. The excess r over 2n in the sum of the root norms is both
    the norm of g and twice the norm A of the removed component. Neither
    the roots nor the residual need to be nonzero. -/
theorem projected_energy (w : rw_marked Q e o f M D P)
    (nn : am_star Q e o n n) (rv : Aligned Q e v)
    (uv : am_mul Q e o u v n) (ul : IntrinsicSum Q u l v) :
    ∃ a b s t x y j k r p m i g z C U D V A B,
      IntrinsicSum Q u v a ∧ NormAt Q e o a s ∧ NormAt Q e o l t ∧
      NormAt Q e o u x ∧ NormAt Q e o v y ∧ IntrinsicSum Q x y j ∧
      IntrinsicSum Q j j k ∧ IntrinsicSum Q s t k ∧
      IntrinsicSum Q n n b ∧ IntrinsicSum Q b r j ∧ ro_real_square Q e o r ∧
      am_star Q e o u p ∧ IntrinsicSum Q e m o ∧ IntrinsicSum Q e e i ∧
      IntrinsicSum Q p g v ∧ NormAt Q e o g r ∧
      hs_pair Q e o true v p v p j ∧ hs_pair Q e o true e m e m i ∧
      hs_pair Q e o true v p e m g ∧ hs_drop Q e o true v p e m z C U D V ∧
      hs_pair Q e o true C U C U A ∧ hs_pair Q e o true D V D V B ∧
      IntrinsicSum Q A B j ∧ IntrinsicSum Q A A r ∧
      (SameRow Q r o ↔ am_star Q e o u v) ∧ (SameRow Q A o ↔ am_star Q e o u v) := by
  obtain ⟨a,b,_,_,_,s,t,x,y,j,k,r,ua,nb,_,_,_,_,sa,lt,ux,vy,xy,jj,st,br,sq,zero⟩ :=
    split_energy w nn rv uv ul
  obtain ⟨p,up,px⟩ := ux
  obtain ⟨q,vq,qy⟩ := vy
  have group := an_group w
  have add0 := group.reversible.toProbeSum.zero group.origin
  have rp := am_star_axis w (am_star_rev w up)
  have pp := hs_pair_product w up (aq_comm w px rp)
  have vv := hs_pair_product w (am_star_rev w vq) qy
  obtain ⟨g,pg⟩ := group.reversible.onto p v
  obtain ⟨_,h,gh,gs⟩ := scalar_norm w (az_diff_axis w rp rv pg)
  have bs := plane_gap w vv pp pg (hs_pair_product w (am_star_rev w gh) gs)
    (hs_pair_product w up (aq_comm w uv rv))
    (hs_pair_product w (am_star_rev w vq) (mul_star w uv up vq nn)) (an_swap w xy) nb
  have gr := am_move w gs am_refl am_refl (group.cancel bs br am_refl)
  obtain ⟨m,em,_⟩ := group.inverse e
  obtain ⟨i,ee⟩ := group.reversible.toProbeSum.total e e
  have ni : ¬ SameRow Q i o :=
    fun h => am_one_live w (ri_half_unique w ee (add0 o).1 h)
  have xx : hs_pair Q e o true v p v p j :=
    ⟨q,y,x,x,vq,qy,pp,am_refl,an_swap w xy⟩
  have yy : hs_pair Q e o true e m e m i :=
    ⟨e,e,e,e,am_star_one,am_one_left,hs_two_negatives w em em (ap_scalar w am_unit),am_refl,ee⟩
  obtain ⟨d,pd,_⟩ := group.inverse p
  have pm := hs_pair_product w (an_self w em) ((an_right w em rp).mpr pd)
  have xp : hs_pair Q e o true v p e m g :=
    ⟨e,v,d,d,am_star_one,am_one_right w rv,pm,am_refl,
      defect_assoc w (an_swap w pg) pd (add0 g).2⟩
  obtain ⟨z,C,U,D,V,drop⟩ := hs_drop_total w rv p yy ni
  obtain ⟨A,B,_,_,aa,bb,_,_,ab,ia,_⟩ :=
    hs_decompose w xx yy ni xp (hs_swap w xp gh) gr drop
  exact ⟨a,b,s,t,x,y,j,k,r,p,m,i,g,z,C,U,D,V,A,B,ua,sa,lt,⟨p,up,px⟩,⟨q,vq,qy⟩,xy,jj,st,
    nb,br,sq,up,em,ee,pg,⟨h,gh,gr⟩,xx,yy,xp,drop,aa,bb,ab,
    ad_right w group ee am_one_left am_one_left ia,zero,
    fun az => zero.mp ((am_zero w ia).mpr (.inr az)),
    fun eq => ((am_zero w ia).mp (zero.mpr eq)).resolve_left ni⟩

#print axioms projected_energy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
