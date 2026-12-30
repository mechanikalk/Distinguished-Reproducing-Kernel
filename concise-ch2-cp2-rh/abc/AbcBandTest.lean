import AbcBandTransfer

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

/-- Use the same two rows B,t for all decompositions of a given cube.
    Only the four residues and one gcd enter after they have been chosen. -/
def AbcBandTest (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      ∀ m v c B t, rc_count Q e o m → am_mul Q e o m m v → am_mul Q e o m v c →
        Smaller Q e o h c → AbcFoldBase Q e o m B → AbcWindow Q e o c t →
        ∀ a b u n g, rc_count Q e o a → rc_count Q e o b →
          (¬ SameRow Q a o) → (¬ SameRow Q b o) → IntrinsicSum Q a b c →
          am_mul Q e o a b u → am_mul Q e o u c n →
          AbcWindowHit Q e o t a b c B → CountGCD Q e o B n g →
          AbcEstimate Q e o c g k e

theorem abc_band_forward (w : rw_marked Q e o f M D P)
    (all : AbcUniform Q e o) : AbcBandTest Q e o := by
  intro k hk nk
  obtain ⟨h,hh,nh,stop⟩ := abc_uniform_tail w all k hk nk
  refine ⟨h,hh,nh,?_⟩
  intro m v c B t hm _ _ high base clock a b u n g ha hb na nb sum ab uc hit gcd
  obtain ⟨r,point,_,unique,_⟩ :=
    (abc_band_reading w hm base clock ha hb na nb sum ab uc).mp hit
  refine abc_estimate_move w (r := r) ?_ am_refl (unique g gcd) am_refl
  rintro x y z ⟨ck,⟨l,kl,rl⟩,ey⟩
  have eq := am_congr w ey am_one_left am_refl am_refl
  have hc := count_add w ha hb sum
  have rz := rpow_move w rl am_refl am_refl (am_rev eq)
  exact (abc_order w (abc_power_count w hc ck) (abc_power_count w point.2.2.2.2.2.2.2.1 rz)).resolve_right
    fun fail => read_no_back w high (stop a b c n r l x z point kl ck rz fail)

/-- The coefficient is chosen before m and covers small heights too. -/
theorem abc_band_back (w : rw_marked Q e o f M D P)
    (test : AbcBandTest Q e o) : AbcBandBound Q e o := by
  intro k hk nk
  obtain ⟨h,hh,nh,stop⟩ := test k hk nk
  obtain ⟨I,hk',hI,nI,_⟩ := abc_power w hh nh hk
  refine ⟨I,hI,nI,?_⟩
  rintro a b c n r m point band x y z ⟨ck,⟨l,kl,rl⟩,Iy⟩
  obtain ⟨hc,_,hn,nn,hr,nr,_⟩ := abc_positive w point
  have hy := abc_power_count w hr rl
  have nz := aq_live w Iy nI (abc_power_live w hr nr rl)
  rcases abc_order w hc hh with low|high
  · exact within_trans w (abc_power_mono w hc hh low ck hk') (divisor_within w hI nz ⟨y,hy,Iy⟩)
  obtain ⟨B,base,cut,_⟩ := abc_fold_base w band.1
  obtain ⟨t,clock⟩ := abc_window_clock w hc
  have hit := abc_band_hit w band cut clock point
  have rb := ((abc_window_first w clock point (abc_within_self w c)).2 B base.1).mp hit
  have gcd := abc_band_gcd w band.1 base hn nn point.2.2.2.2.2.2.2 rb
  obtain ⟨v,mm,mv⟩ := band.2.1
  obtain ⟨ha,hb,na,nb,_,sum,⟨u,ab,uc⟩,_⟩ := point
  have xy := stop m v c B t band.1 mm mv high base clock a b u n r ha hb na nb sum ab uc hit gcd
    x y y ⟨ck,⟨l,kl,rl⟩,am_one_left⟩
  exact within_trans w xy (divisor_within w hy nz ⟨I,hI,aq_comm w Iy (cd_axis w hy)⟩)

theorem abc_band_iff (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcBandTest Q e o :=
  ⟨abc_band_forward w,fun test => (abc_band_bound w).mpr (abc_band_back w test)⟩

#print axioms AbcBandTest
#print axioms abc_band_forward
#print axioms abc_band_back
#print axioms abc_band_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
