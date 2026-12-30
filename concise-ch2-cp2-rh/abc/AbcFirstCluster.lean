import AbcFirstTower
import AbcFirstSmall
import AbcFirstNarrow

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

variable {B F H K L R W : X}

/-- A positive coprime sum lies strictly above the unit. -/
theorem abc_first_above (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) : Smaller Q e o e c := by
  obtain ⟨ha,hb,na,nb,_,sum,_⟩ := point
  exact abc_smooth_above w (count_one w) (count_add w ha hb sum)
    (divisor_within w (count_one w) na ⟨a,ha,am_one_left⟩) ⟨b,hb,nb,sum⟩

/-- A width is read by multiplying the gap, avoiding division.
    At F positive the right endpoint is at most u + u/F. -/
def AbcFirstNear (Q : X → X → Prop) (e o F u v : X) : Prop :=
  ∃ g a, rc_count Q e o g ∧ IntrinsicSum Q u g v ∧ am_mul Q e o F g a ∧ Within Q e o a u

/-- Every selected height forces a short interval at the same
    later index j. All common gaps on the interval contain B.
    The length and reciprocal width are both chosen before j. -/
def AbcFirstCluster (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ t F k, rc_count Q e o t → rc_count Q e o F → rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ j, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧
      ∀ c, AbcEarlyHeight Q e o k c →
        ∃ u v B W, rc_count Q e o u ∧ Smaller Q e o e u ∧ Within Q e o c u ∧
          AbcEarlyHeight Q e o j u ∧ AbcFirstNear Q e o F u v ∧
          rc_count Q e o B ∧ (¬ SameRow Q B o) ∧ rpow_at Q e o u t W ∧ Within Q e o W B ∧
          ∀ X', rc_count Q e o X' → AbcFirstBand Q e o j u v X' → CountDvd Q e o B X'

theorem abc_first_cluster (w : rw_marked Q e o f M D P) : AbcFirstCluster Q e o := by
  intro t F k ht hF hk nk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨p,m,hp,np,_,hm,nm,tower⟩ := abc_first_tower w two ht
  obtain ⟨l,Fl⟩ := plus F e
  obtain ⟨M,hM,lp⟩ := cd_mul w (rc_succ hF Fl) hp
  obtain ⟨L,hL,Mm⟩ := cd_mul w hM hm
  have nL := aq_live w Mm (aq_live w lp (roc_live w hF Fl) np) nm
  obtain ⟨K,hK,nK,start⟩ := abc_first_small w two hL nL hk nk
  obtain ⟨j,hj,nj,grow,_⟩ := tower K hK nK
  refine ⟨j,hj,nj,?_⟩
  intro c pick
  obtain ⟨a,b,h,R,ch,hit,La,Rh⟩ := start c pick
  have copy := hit
  obtain ⟨_,_,_,point,_⟩ := copy
  obtain ⟨hh,nh,_⟩ := abc_positive w point
  obtain ⟨y,hy,ma⟩ := cd_mul w hm point.1
  obtain ⟨z,add⟩ := plus h y
  have hz := count_add w hh hy add
  have nz := abc_add_live w hh hy nh add
  have env : AbcFirstEnvelope Q e o m a h z := ⟨y,z,ma,add,abc_within_self w z⟩
  obtain ⟨u,hu',hu,nu,_⟩ := abc_power w hh nh hp
  obtain ⟨v,hv',_⟩ := abc_power w hz nz hp
  obtain ⟨T,_,My⟩ := cd_mul w hM hy
  have MR := am_move w My am_refl am_refl (am_rev (am_assoc w Mm ma La My))
  have near := abc_first_narrow w hh nh hy add hp np hF Fl lp MR Rh hu' hv'
  obtain ⟨B,W,hB,nB,_,ut,WB,_,forced⟩ := grow.2 a b h z u v hit hz (.inr env) hu' hv'
  have hU := divisor_within w hh nu (abc_fold_divides w hh np hu')
  have eu := (abc_order w hu (count_one w)).resolve_left (fun ue =>
    read_no_back w (abc_first_above w point) (within_trans w hU ue))
  obtain ⟨_,_,inner⟩ := grow.1 a b h u hit hu'
  exact ⟨u,v,B,W,hu,eu,within_trans w ch hU,abc_first_pick w hj inner,near,hB,nB,ut,WB,
    abc_first_product_band w hj forced⟩

#print axioms abc_first_above
#print axioms AbcFirstNear
#print axioms AbcFirstCluster
#print axioms abc_first_cluster
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
