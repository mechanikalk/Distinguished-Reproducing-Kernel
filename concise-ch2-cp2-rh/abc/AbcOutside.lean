import AbcFurther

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

variable {A B C : X → Prop}

/-- One multiplier is chosen before any sum, images, or motion.
    The remaining clause concerns every motion that eventually
    accepts the unit but fails the small-gap tests at exponent k. -/
def AbcOutsideBound (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      ∀ a b c A B C s v x y z, rc_count Q e o a → rc_count Q e o b →
        (¬ SameRow Q a o) → (¬ SameRow Q b o) → CountCoprime Q e o a b → IntrinsicSum Q a b c →
        AbcImage Q e o a A → AbcImage Q e o b B → AbcImage Q e o c C →
        rc_count Q e o s → (¬ SameRow Q s o) → AbcReaches Q e o a b A B C s →
        am_mul Q e o s s v → AbcOutsideAt Q e o a b A B C k v →
        AbcReading Q e o c s k h x y z → Within Q e o x z

theorem abc_uniform_outside (w : rw_marked Q e o f M D P) (bound : AbcUniform Q e o) :
    AbcOutsideBound Q e o := by
  intro k hk nk
  obtain ⟨h,hh,nh,all⟩ := bound k hk nk
  refine ⟨h,hh,nh,?_⟩
  rintro a b c A B C s v x y z ha hb na nb cop sum ia ib ic hs ns reach _ _ ⟨ck,⟨l,kl,sl⟩,hy⟩
  obtain ⟨t,ht,ab⟩ := cd_mul w ha hb
  obtain ⟨n,hn,tc⟩ := cd_mul w ht (count_add w ha hb sum)
  have nc := fun co => na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
    ((ag_rows w am_refl am_refl co).mp sum)).1
  obtain ⟨r,rad⟩ := abc_radical_exists w hn (aq_live w tc (aq_live w ab na nb) nc)
  have point : AbcPoint Q e o a b c n r := ⟨ha,hb,na,nb,cop,sum,⟨t,ab,tc⟩,rad⟩
  have rs := (abc_reaches_iff w point ia ib ic hs).mp reach
  obtain ⟨p,_,rl,_⟩ := rpow_total w (cd_axis w rad.1) (rc_succ hk kl)
  have hp := abc_power_count w rad.1 rl
  obtain ⟨q,_,hq⟩ := cd_mul w hh hp
  have py := divisor_within w hp (abc_power_live w hs ns sl) (abc_dvd_power w rs rl sl)
  exact within_trans w (all a b c n r x p q point ⟨ck,⟨l,kl,rl⟩,hq⟩)
    (abc_mul_mono w hh (abc_power_count w hs sl) (abc_within_self w h) py hq hy)

/-- If the explicit multiplier 2^k fails, then every further
    multiplier allowed at this index must leave all positive
    accepted gaps outside the smaller summand. -/
theorem abc_force_outside (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (ss : am_mul Q e o s s v)
    (two : IntrinsicSum Q e e d) (dk : rpow_at Q e o d k j)
    (read : AbcReading Q e o c s k j x y z) (zx : Smaller Q e o z x) :
    AbcOutsideAt Q e o a b A B C k v := by
  intro q m t hq nq qk mv vq g hg ng hit
  rcases abc_order w hg point.1 with ga|ag
  · rcases abc_order w hg point.2.1 with gb|bg
    · exact (read_no_back w zx
        (abc_allowed_factor w point ia ib ic hs ns ss hq nq vq hg ng ga gb hit two dk qk mv read)).elim
    exact .inr bg
  exact .inl ag

/-- At the same index, add the explicit multiplier to the one
    supplied for the remaining cases. No decision on the entire
    family of further multipliers is needed. -/
theorem abc_outside_uniform (w : rw_marked Q e o f M D P) (bound : AbcOutsideBound Q e o) :
    AbcUniform Q e o := by
  intro k hk nk
  obtain ⟨h,hh,nh,all⟩ := bound k hk nk
  obtain ⟨d,j,two,dk,hj,nj,_⟩ := abc_pair_uniform w k hk
  obtain ⟨m,hjadd⟩ := (an_group w).reversible.toProbeSum.total h j
  have nm : ¬ SameRow Q m o := fun mo => nh (ro_proper w (roc_nonnegative w hh)
    (roc_nonnegative w hj) ((ag_rows w am_refl am_refl mo).mp hjadd)).1
  refine ⟨m,count_add w hh hj hjadd,nm,?_⟩
  rintro a b c n r x y z point ⟨ck,⟨l,kl,rl⟩,my⟩
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  have hy := abc_power_count w hr rl
  obtain ⟨p,hp,jy⟩ := cd_mul w hj hy
  rcases abc_order w (abc_power_count w hc ck) hp with xp|px
  · exact within_trans w xp (abc_mul_mono w hj hy ⟨h,hh,an_swap w hjadd⟩ (abc_within_self w y) jy my)
  obtain ⟨A,ia⟩ := abc_image_exists w point.1 point.2.2.1
  obtain ⟨B,ib⟩ := abc_image_exists w point.2.1 point.2.2.2.1
  obtain ⟨C,ic⟩ := abc_image_exists w hc nc
  obtain ⟨v,_,rr⟩ := cd_mul w hr hr
  have reach := (abc_reaches_iff w point ia ib ic hr).mpr (cd_self w hr)
  have outside := abc_force_outside w point ia ib ic hr nr rr two dk
    (show AbcReading Q e o c r k j x y p from ⟨ck,⟨l,kl,rl⟩,jy⟩) px
  obtain ⟨q,_,hq⟩ := cd_mul w hh hy
  obtain ⟨ha,hb,na,nb,cop,sum,_⟩ := point
  exact within_trans w (all a b c A B C r v x y q ha hb na nb cop sum ia ib ic hr nr reach
    rr outside ⟨ck,⟨l,kl,rl⟩,hq⟩) (abc_mul_mono w hh hy ⟨j,hj,hjadd⟩ (abc_within_self w y) hq my)

theorem abc_outside_iff_uniform (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcOutsideBound Q e o :=
  ⟨abc_uniform_outside w,abc_outside_uniform w⟩

#print axioms AbcOutsideBound
#print axioms abc_uniform_outside
#print axioms abc_force_outside
#print axioms abc_outside_uniform
#print axioms abc_outside_iff_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
