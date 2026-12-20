import AbcSlopeBand
import AbcSlopeThreshold
import AbcSlopeExceptions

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

variable {B : X}

/-- The same repeat data with a linear comparison at the actual sum. -/
def AbcSlopeLinear (Q : X → X → Prop) (e o B x y z a b c : X) : Prop :=
  ∃ n r u, AbcPoint Q e o a b c n r ∧
    AbcRepeatLeg Q e o a x ∧ AbcRepeatLeg Q e o b y ∧ AbcRepeatLeg Q e o c z ∧
    am_mul Q e o B r u ∧ Within Q e o u c

theorem abc_slope_linear (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (nz : ¬ SameRow Q z o) (hB : rc_count Q e o B) (eB : Smaller Q e o e B) :
    ∃ d, AbcDigits Q e o B z d ∧ AbcAtMost Q e o d (AbcSlopeLinear Q e o B x y z) := by
  obtain ⟨p,hp,xy⟩ := cd_mul w hx hy
  obtain ⟨q,_,pz⟩ := cd_mul w hp hz
  obtain ⟨d,digits⟩ := abc_digits_exists w hB eB hz nz
  refine ⟨d,digits,abc_fewer (abc_slope_band w hx hy hz xy pz hB eB digits) ?_⟩
  rintro a b c ⟨n,r,_,point,ax,bY,cz,Br,uc⟩
  obtain ⟨t,ht,ab⟩ := cd_mul w point.1 point.2.1
  obtain ⟨v,_,Bt⟩ := cd_mul w hB ht
  exact ⟨n,r,t,v,point,abc_repeat_leg_dvd w ax,abc_repeat_leg_dvd w bY,
    abc_repeat_leg_dvd w cz,ab,Bt,(abc_slope_threshold w point ax bY cz xy pz hB Br ab Bt).mp uc⟩

theorem abc_repeat_leg_unique (w : rw_marked Q e o f M D P)
    (na : ¬ SameRow Q a o) (first : AbcRepeatLeg Q e o a x)
    (second : AbcRepeatLeg Q e o b y) (same : SameRow Q a b) : SameRow Q x y := by
  obtain ⟨_,u,ra,ux⟩ := first
  obtain ⟨_,v,rb,vy⟩ := second
  have nu : ¬ SameRow Q u o := fun uo => na ((am_zero w ux).mpr (.inl uo))
  have uv := abc_radical_unique w ra rb same
  exact (am_cancel w nu ux (am_move w vy (am_rev uv) am_refl am_refl)).mpr same

/-- Every actual exception determines one class up to agreement of
    rows. No witness to membership in a class is required as input. -/
theorem abc_slope_cover (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (rl : rpow_at Q e o r l u) (ck : rpow_at Q e o c k v) (ex : Smaller Q e o u v) :
    ∃ x y z, AbcSlopeException Q e o k l x y z a b c ∧
      ∀ i j d, AbcSlopeException Q e o k l i j d a b c →
        SameRow Q x i ∧ SameRow Q y j ∧ SameRow Q z d := by
  obtain ⟨x,y,z,ax,bY,cz⟩ := abc_repeat_legs w point
  refine ⟨x,y,z,⟨n,r,u,v,point,ax,bY,cz,rl,ck,ex⟩,?_⟩
  rintro i j d ⟨_,_,_,_,_,ai,bj,cd,_⟩
  exact ⟨abc_repeat_leg_unique w point.2.2.1 ax ai am_refl,
    abc_repeat_leg_unique w point.2.2.2.1 bY bj am_refl,
    abc_repeat_leg_unique w (abc_positive w point).2.1 cz cd am_refl⟩

#print axioms AbcSlopeLinear
#print axioms abc_slope_linear
#print axioms abc_repeat_leg_unique
#print axioms abc_slope_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
