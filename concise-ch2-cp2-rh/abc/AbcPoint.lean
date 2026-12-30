import AbcCap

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

/-- One additive triple and the generator of the joint intersection.
    The unit, origin and contact relation are shared by all three legs. -/
def AbcPoint (Q : X → X → Prop) (e o a b c n r : X) : Prop :=
  rc_count Q e o a ∧ rc_count Q e o b ∧ (¬ SameRow Q a o) ∧ (¬ SameRow Q b o) ∧
  CountCoprime Q e o a b ∧ IntrinsicSum Q a b c ∧
  (∃ t, am_mul Q e o a b t ∧ am_mul Q e o t c n) ∧ AbcRadical Q e o n r

/-- Every positive coprime pair is tested. -/
theorem abc_point_exists (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) (cop : CountCoprime Q e o a b) :
    ∃ c n r, AbcPoint Q e o a b c n r := by
  obtain ⟨c,sum⟩ := (an_group w).reversible.toProbeSum.total a b
  have nc := fun co => na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
    ((ag_rows w am_refl am_refl co).mp sum)).1
  obtain ⟨t,ht,ab⟩ := cd_mul w ha hb
  obtain ⟨n,hn,tc⟩ := cd_mul w ht (count_add w ha hb sum)
  obtain ⟨r,rad⟩ := abc_radical_exists w hn (aq_live w tc (aq_live w ab na nb) nc)
  exact ⟨c,n,r,ha,hb,na,nb,cop,sum,⟨t,ab,tc⟩,rad⟩

theorem abc_positive (w : rw_marked Q e o f M D P) (point : AbcPoint Q e o a b c n r) :
    rc_count Q e o c ∧ (¬ SameRow Q c o) ∧ rc_count Q e o n ∧ (¬ SameRow Q n o) ∧
    AbcIndicator Q e o n r := by
  obtain ⟨ha,hb,na,nb,_,sum,⟨t,ab,tc⟩,rad⟩ := point
  have hc := count_add w ha hb sum
  have nc : ¬ SameRow Q c o := fun co => na
    (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
      ((ag_rows w am_refl am_refl co).mp sum)).1
  have hn := count_mul w (count_mul w ha hb ab) hc tc
  have nn := aq_live w tc (aq_live w ab na nb) nc
  exact ⟨hc,nc,hn,nn,(abc_radical_iff w hn nn).mp rad⟩

theorem abc_point_unique (w : rw_marked Q e o f M D P)
    (left : AbcPoint Q e o a b c n r) (right : AbcPoint Q e o x y d m s)
    (ax : SameRow Q a x) (by' : SameRow Q b y) :
    SameRow Q c d ∧ SameRow Q n m ∧ SameRow Q r s := by
  obtain ⟨_,_,_,_,_,sum,⟨t,ab,tc⟩,rad⟩ := left
  obtain ⟨_,_,_,_,_,sum',⟨u,xy,ud⟩,rad'⟩ := right
  have cd := (an_group w).single ((ag_rows w ax by' am_refl).mp sum) sum'
  have nm := am_congr w tc ud (am_congr w ab xy ax by') cd
  exact ⟨cd,nm,abc_radical_unique w rad rad' nm⟩

/-- The three output rows are the two powers and the scaled second power. -/
def AbcReading (Q : X → X → Prop) (e o c r k d x y z : X) : Prop :=
  rpow_at Q e o c k x ∧ (∃ l, IntrinsicSum Q k e l ∧ rpow_at Q e o r l y) ∧ am_mul Q e o d y z

theorem abc_reading_exists (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hk : rc_count Q e o k)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ x y z, AbcReading Q e o c r k d x y z ∧ rc_count Q e o x ∧ rc_count Q e o y ∧
      rc_count Q e o z ∧ (¬ SameRow Q x o) ∧ (¬ SameRow Q y o) ∧ (¬ SameRow Q z o) ∧
      ∀ i j h, AbcReading Q e o c r k d i j h → SameRow Q x i ∧ SameRow Q y j ∧ SameRow Q z h := by
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨x,ck,hx,nx,sx⟩ := abc_power w hc nc hk
  obtain ⟨y,rl,hy,ny,_⟩ := abc_power w hr nr (rc_succ hk kl)
  obtain ⟨z,hz,dy⟩ := cd_mul w hd hy
  refine ⟨x,y,z,⟨ck,⟨l,kl,rl⟩,dy⟩,hx,hy,hz,nx,ny,aq_live w dy nd ny,?_⟩
  rintro i j h ⟨ci,⟨m,km,rj⟩,dj⟩
  have yj := rpow_congr w rl rj am_refl ((an_group w).single kl km)
  exact ⟨sx _ ci,yj,am_congr w dy dj am_refl yj⟩

/-- The multiplier precedes the triple. No multiplicity restriction. -/
def AbcUniform (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ d, rc_count Q e o d ∧ (¬ SameRow Q d o) ∧
      ∀ a b c n r x y z, AbcPoint Q e o a b c n r →
        AbcReading Q e o c r k d x y z → Within Q e o x z

/-- Test whether the exceptional heights are bounded, for each exponent. -/
def AbcTail (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      ∀ a b c n r l x y, AbcPoint Q e o a b c n r → IntrinsicSum Q k e l →
        rpow_at Q e o c k x → rpow_at Q e o r l y → Smaller Q e o y x → Within Q e o c h

#print axioms AbcPoint
#print axioms abc_point_exists
#print axioms abc_positive
#print axioms abc_point_unique
#print axioms AbcReading
#print axioms abc_reading_exists
#print axioms AbcUniform
#print axioms AbcTail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
