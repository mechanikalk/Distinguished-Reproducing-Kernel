import AbcParcelPass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- One row for a pair and exponent, regardless of how many labels
    exceed the power cutoff at that exponent. -/
def AbcParcelLast (Q : X → X → Prop) (e o s a b k : X) : Prop :=
  rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ ∃ l j y z, IntrinsicSum Q k e l ∧
    AbcSmoothEntry Q e o s k l a b j ∧ rpow_at Q e o s k y ∧
    rpow_at Q e o j l z ∧ Smaller Q e o y z

/-- The upper bound holds at k and fails at k+1. -/
theorem abc_parcel_last (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (last : AbcParcelLast Q e o s a b k) :
    ∃ c n r l m x y z v, AbcPoint Q e o a b c n r ∧ CountDvd Q e o r s ∧
      Smaller Q e o s c ∧ IntrinsicSum Q k e l ∧ IntrinsicSum Q l e m ∧
      rpow_at Q e o c k x ∧ rpow_at Q e o s l y ∧ Within Q e o x y ∧
      rpow_at Q e o c l z ∧ rpow_at Q e o s m v ∧ Smaller Q e o v z := by
  obtain ⟨hk,_,l,j,u,t,kl,hit,su,jt,ut⟩ := last
  obtain ⟨sa,sb,cop,hj,nj,c,x,i,y,g,sum,sc,ck,sk,sl,ji,gx,xy⟩ := hit
  obtain ⟨n,r,point,rs⟩ := abc_smooth_point w hs sa sb cop sum sc
  obtain ⟨m,lm⟩ := (an_group w).reversible.toProbeSum.total l e
  obtain ⟨z,cl,_⟩ := abc_power w sc.1 sc.2.1 (rc_succ hk kl)
  obtain ⟨v,sm,_⟩ := abc_power w hs ns (rc_succ (rc_succ hk kl) lm)
  have gu := am_move w ji am_refl (rpow_unique w sk su) am_refl
  exact ⟨c,n,r,l,m,x,y,z,v,point,rs,abc_smooth_strict w hs sc.1 hj nj ck sk ji gx,
    kl,lm,ck,sl,xy,cl,sm,abc_parcel_pass w hs ns sc.1 sc.2.1 hj nj hk kl lm
      su ck gu gx jt ut sm cl⟩

/-- Once the upper comparison fails, every later exponent fails
    because c dominates s in the very same sum. -/
theorem abc_parcel_after (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hk : rc_count Q e o k) (sc : Smaller Q e o s c) (kl : IntrinsicSum Q k e l) (lm : IntrinsicSum Q l e m)
    (cl : rpow_at Q e o c l z) (sm : rpow_at Q e o s m v) (vz : Smaller Q e o v z)
    (ij : IntrinsicSum Q i e j) (ci : rpow_at Q e o c i x)
    (sj : rpow_at Q e o s j y) (xy : Within Q e o x y) : Within Q e o i k := by
  refine (abc_order w (rpow_count ci) hk).resolve_right ?_
  intro ki
  obtain ⟨g,hg,lg⟩ := abc_occurrence_succ w ki kl
  have mg := an_swap w ((rc_add_step w lm (an_swap w lg)).mpr ij)
  obtain ⟨u,sg,hu,nu,_⟩ := abc_power w hs ns hg
  obtain ⟨a,cg,ha,_⟩ := abc_power w hc nc hg
  obtain ⟨d,hd,_,sd⟩ := sc
  have ua := abc_power_mono w hs hc ⟨d,hd,sd⟩ sg cg
  have vy := (rpow_add_iff w sm sg mg).mp sj
  have zx := (rpow_add_iff w cl cg lg).mp ci
  have hz := abc_power_count w hc cl
  obtain ⟨q,_,zu⟩ := cd_mul w hz hu
  have yq := (abc_dilate w (abc_power_count w hs sm) hz hu nu
    (aq_comm w vy (cd_axis w hu)) (aq_comm w zu (cd_axis w hu))).mp vz
  exact read_no_back w yq (within_trans w
    (abc_mul_mono w hz ha (abc_within_self w z) ua zu zx) xy)

#print axioms AbcParcelLast
#print axioms abc_parcel_last
#print axioms abc_parcel_after
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
