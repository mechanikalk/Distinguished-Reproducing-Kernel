import RHDeletionPair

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

/-- The real local shift permits an exceptional branch with two
    real roots. Requiring the difference to be skew-adjoint eliminates
    that branch unless the roots coincide. -/
theorem real_and_skew (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (nn : am_star Q e o n n) (rv : Aligned Q e v) (sp : SplitAt Q e o n z u v)
    (ul : IntrinsicSum Q u l v) :
    am_star Q e o u v ↔ am_star Q e o z z ∧
      ∃ r, am_star Q e o l r ∧ IntrinsicSum Q l r o := by
  have group := an_group w
  have real := split_real w pin nn rv sp
  constructor
  · intro uv
    obtain ⟨r,_,lr,_⟩ := am_star_total w (az_diff_axis w (am_star_axis w uv) rv ul)
    obtain ⟨q,vr⟩ := group.reversible.toProbeSum.total v r
    have qu := am_star_congr w (ap_star_add w uv lr ul vr) (am_star_rev w uv) am_refl
    obtain ⟨s,ls⟩ := group.reversible.toProbeSum.total l r
    have so := group.cancel (az_rotate w ul ls vr)
      (group.reversible.toProbeSum.zero (ra_origin w) u).2 qu
    exact ⟨real.mpr (.inr uv),r,lr,(ag_rows w am_refl am_refl so).mp ls⟩
  rintro ⟨zz,r,lr,neg⟩
  rcases real.mp zz with ⟨uu,vv⟩|uv
  · have rl := am_star_congr w lr (ro_difference w uu vv ul) am_refl
    have ll := (ag_rows w am_refl rl am_refl).mp neg
    have lo := ri_half_unique w ll (group.reversible.toProbeSum.zero (ra_origin w) o).1 am_refl
    exact am_star_move w uu am_refl ((rc_add_zero w lo).mp ul)
  exact uv

/-- The sum A and difference l of the local roots satisfy l² + 4n = A². -/
theorem root_discriminant (w : rw_marked Q e o f M D P)
    (uv : am_mul Q e o u v n) (ul : IntrinsicSum Q u l v)
    (sum : IntrinsicSum Q u v a) (nn : IntrinsicSum Q n n b)
    (bb : IntrinsicSum Q b b c) (aa : am_mul Q e o a a d) (ll : am_mul Q e o l l h) :
    IntrinsicSum Q c h d := by
  have g := an_group w
  have total := g.reversible.toProbeSum.total
  have ru := ad_axis w uv
  obtain ⟨i,ri,uu,_⟩ := ah_sum w ru ru
  obtain ⟨j,vv⟩ := total v v
  have il := defect_assoc w uu ul sum
  have al := defect_assoc w (an_swap w sum) ul vv
  obtain ⟨_,iv',_⟩ := am_total w ri v
  have iv := am_move w iv' am_refl am_refl (g.single (ad_right w g uu uv uv iv') nn)
  obtain ⟨_,ij',_⟩ := am_total w ri j
  have ij := am_move w ij' am_refl am_refl (g.single (ag_distrib w vv iv iv ij') bb)
  obtain ⟨_,ia,_⟩ := am_total w ri a
  obtain ⟨_,il',_⟩ := am_total w ri l
  obtain ⟨_,la,_⟩ := am_total w (ad_axis w ll) a
  have li := aq_comm w il' (ad_axis w ll)
  exact defect_assoc w (ag_distrib w al ia il' ij)
    (ag_distrib w il li ll la) (ad_right w g il ia la aa)

/-- The two diagonal readings give twice the sum of the root norms.
    Their excess over 4n is twice the squared distance from v to u*. -/
def SplitEnergy (Q : X → X → Prop) (e o n u v l : X) : Prop :=
  ∃ a b c d h s t x y j k r,
    IntrinsicSum Q u v a ∧ IntrinsicSum Q n n b ∧ IntrinsicSum Q b b c ∧
    am_mul Q e o a a d ∧ am_mul Q e o l l h ∧ IntrinsicSum Q c h d ∧
    NormAt Q e o a s ∧ NormAt Q e o l t ∧
    NormAt Q e o u x ∧ NormAt Q e o v y ∧ IntrinsicSum Q x y j ∧
    IntrinsicSum Q j j k ∧ IntrinsicSum Q s t k ∧
    IntrinsicSum Q b r j ∧ ro_real_square Q e o r ∧
    (SameRow Q r o ↔ am_star Q e o u v)

theorem split_energy (w : rw_marked Q e o f M D P)
    (nn : am_star Q e o n n) (rv : Aligned Q e v)
    (uv : am_mul Q e o u v n) (ul : IntrinsicSum Q u l v) :
    SplitEnergy Q e o n u v l := by
  have g := an_group w
  have total := g.reversible.toProbeSum.total
  have ru := ad_axis w uv
  obtain ⟨a,ra,sum,_⟩ := ah_sum w ru rv
  have rl := az_diff_axis w ru rv ul
  obtain ⟨b,nb⟩ := total n n
  obtain ⟨c,bc⟩ := total b b
  obtain ⟨d,aa,_⟩ := am_total w ra a
  obtain ⟨h,ll,_⟩ := am_total w rl l
  obtain ⟨s,as'⟩ := scalar_norm w ra
  obtain ⟨t,lt⟩ := scalar_norm w rl
  obtain ⟨x,p,up,ux⟩ := scalar_norm w ru
  obtain ⟨y,q,vq,vy⟩ := scalar_norm w rv
  obtain ⟨j,xy⟩ := total x y
  obtain ⟨k,jj⟩ := total j j
  have rp := am_star_axis w (am_star_rev w up)
  obtain ⟨_,r,pr,dr,zero⟩ := plane_distance w v p
  refine ⟨a,b,c,d,h,s,t,x,y,j,k,r,sum,nb,bc,aa,ll,root_discriminant w uv ul sum nb bc aa ll,
    as',lt,⟨p,up,ux⟩,⟨q,vq,vy⟩,xy,jj,?_,?_,ro_diag w dr,?_⟩
  · obtain ⟨i,ui,_⟩ := ap_total w u v
    obtain ⟨m,vm,_⟩ := ap_total w v u
    obtain ⟨_,im⟩ := total i m
    have xx := hs_pair_product w (am_star_rev w up) ux
    have yy := hs_pair_product w (am_star_rev w vq) vy
    have gap := plane_gap w yy xx ul (norm_pair_axis w lt) vm ui (an_swap w xy) (an_swap w im)
    obtain ⟨w₁,xi⟩ := total x i
    obtain ⟨w₂,ym⟩ := total y m
    obtain ⟨_,ab⟩ := total w₁ w₂
    have norm := ap_add w (ah_add_right w xx ui sum xi)
      (ah_add_right w vm yy sum (an_swap w ym)) sum ab
    have join := raq_medial w xi ym xy im
      ((ag_rows w am_refl am_refl (ap_unique w norm (norm_pair_axis w as'))).mp ab)
    exact defect_assoc w join gap jj
  · have pp := hs_pair_product w up (aq_comm w ux rp)
    have vv := hs_pair_product w (am_star_rev w vq) vy
    exact plane_gap w vv pp pr dr (hs_pair_product w up (aq_comm w uv rv))
      (hs_pair_product w (am_star_rev w vq) (mul_star w uv up vq nn)) (an_swap w xy) nb
  exact zero.trans ⟨fun z => am_star_move w up am_refl (am_rev z),
    fun z => am_star_congr w z up am_refl⟩

#print axioms root_discriminant
#print axioms split_energy
#print axioms real_and_skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
