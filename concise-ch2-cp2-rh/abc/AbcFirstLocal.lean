import AbcFirstCluster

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

variable {B F H W E : X}

/-- Allow a different positive input at each start u. Read only
    the selected heights in the short interval starting there. -/
def AbcFirstTrial (Q : X → X → Prop) (e o E F j u : X) : Prop :=
  ∃ x H, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧
    rpow_at Q e o u E H ∧ Within Q e o x H ∧
    ∀ i n, Turn Q e o i → AbcColumnMotion Q e i x n →
      ∀ c, rc_count Q e o c → AbcFirstNear Q e o F u c → AbcEarlyHeight Q e o j c →
        CongruentCount Q e o c e n

/-- The exponent and reciprocal width are independent of the index.
    The starting threshold can depend on the index. -/
def AbcFirstLocal (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ E F, rc_count Q e o E ∧ (¬ SameRow Q E o) ∧ rc_count Q e o F ∧ (¬ SameRow Q F o) ∧
    ∀ j, rc_count Q e o j → (¬ SameRow Q j o) →
      ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
        ∀ u, rc_count Q e o u → Smaller Q e o Z u → AbcEarlyHeight Q e o j u →
          AbcFirstTrial Q e o E F j u

/-- A passing input supplies its own square as a common gap.
    Every intermediate height satisfies the same width comparison. -/
theorem abc_first_trial (w : rw_marked Q e o f M D P)
    (hF : rc_count Q e o F) (near : AbcFirstNear Q e o F u v)
    (test : AbcFirstTrial Q e o E F j u) :
    ∃ x H a, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧
      rpow_at Q e o u E H ∧ Within Q e o x H ∧
      am_mul Q e o x x a ∧ AbcFirstBand Q e o j u v a := by
  obtain ⟨x,H,hx,nx,uE,xH,check⟩ := test
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨⟨n,ret⟩,read⟩ := abc_column_motion w hi hx xx
  refine ⟨x,H,a,hx,nx,uE,xH,xx,?_⟩
  rintro c hc ⟨b,hb,ub⟩ cv hit
  obtain ⟨g,r,hg,ug,Fg,ru⟩ := near
  obtain ⟨s,_,Fb⟩ := cd_mul w hF hb
  have bg := abc_first_narrow_cancel w ub ug cv
  have sr := abc_mul_mono w hF hg (abc_within_self w F) bg Fb Fg
  have local' : AbcFirstNear Q e o F u c := ⟨b,s,hb,ub,Fb,within_trans w sr ru⟩
  exact residue_gap_dvd w hc ha (an_swap w ((read n).mp ret))
    (check i n hi ret c hc local' hit)

/-- A common divisor at least u^(2E+1) rules out every trial
    through u^E, including one chosen after the starting height. -/
theorem abc_first_exclude (w : rw_marked Q e o f M D P)
    (hF : rc_count Q e o F) (EE : IntrinsicSum Q E E l) (lt : IntrinsicSum Q l e t)
    (hu : rc_count Q e o u) (eu : Smaller Q e o e u)
    (near : AbcFirstNear Q e o F u v) (hB : rc_count Q e o B)
    (ut : rpow_at Q e o u t W) (WB : Within Q e o W B)
    (force : ∀ X', rc_count Q e o X' → AbcFirstBand Q e o j u v X' → CountDvd Q e o B X') :
    ¬ AbcFirstTrial Q e o E F j u := by
  intro test
  obtain ⟨x,H,a,hx,nx,uE,xH,xx,pass⟩ := abc_first_trial w hF near test
  have Ba := divisor_within w hB (aq_live w xx nx nx) (force a (count_mul w hx hx xx) pass)
  have hH := abc_power_count w hu uE
  obtain ⟨y,_,HH⟩ := cd_mul w hH hH
  have ay := abc_mul_mono w hx hH xH xH xx HH
  have yW := (abc_index_strict w hu eu (rpow_add w uE uE EE HH) ut).mp
    ⟨e,count_one w,am_one_live w,lt⟩
  exact read_no_back w yW (within_trans w WB (within_trans w Ba ay))

/-- The later index is fixed before the first selected height is
    given. Every starting height forces failure of the short
    interval test at an equal or larger height. -/
theorem abc_first_obstruction (w : rw_marked Q e o f M D P)
    (hE : rc_count Q e o E) (hF : rc_count Q e o F)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ j, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧
      ∀ c, AbcEarlyHeight Q e o k c →
        ∃ u, rc_count Q e o u ∧ Within Q e o c u ∧ AbcEarlyHeight Q e o j u ∧
          ¬ AbcFirstTrial Q e o E F j u := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,EE⟩ := plus E E
  obtain ⟨t,lt⟩ := plus l e
  obtain ⟨j,hj,nj,all⟩ := abc_first_cluster w t F k
    (rc_succ (count_add w hE hE EE) lt) hF hk nk
  refine ⟨j,hj,nj,?_⟩
  intro c pick
  obtain ⟨u,v,B,W,hu,eu,cu,sel,near,hB,_,ut,WB,force⟩ := all c pick
  exact ⟨u,hu,cu,sel,abc_first_exclude w hF EE lt hu eu near hB ut WB force⟩

#print axioms AbcFirstTrial
#print axioms AbcFirstLocal
#print axioms abc_first_trial
#print axioms abc_first_exclude
#print axioms abc_first_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
