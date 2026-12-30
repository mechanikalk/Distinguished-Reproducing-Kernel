import AbcFirstLocal
import AbcFirstBound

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

variable {E F H Z N Y U V : X}

/-- A polynomial bound in a fixed short interval suffices, even
    just at starts that are themselves selected. -/
theorem abc_first_polynomial (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcFirstLocal Q e o := by
  refine (abc_tail_iff w).trans ⟨?_,?_⟩
  · intro tail
    refine ⟨e,e,count_one w,am_one_live w,count_one w,am_one_live w,?_⟩
    intro j hj nj
    obtain ⟨Z,hZ,nZ,all⟩ := tail j hj nj
    refine ⟨Z,hZ,nZ,?_⟩
    intro u _ Zu hit
    obtain ⟨a,b,n,r,l,x,y,pt,jl,uj,rl,yx⟩ := (abc_common_height w).mp hit
    exact (read_no_back w Zu (all a b u n r l x y pt jl uj rl yx)).elim
  rintro ⟨E,F,hE,_,hF,_,small⟩ k hk nk
  obtain ⟨j,hj,nj,send⟩ := abc_first_obstruction w hE hF hk nk
  obtain ⟨Z,hZ,nZ,all⟩ := small j hj nj
  refine ⟨Z,hZ,nZ,?_⟩
  intro a b c n r l x y point kl ck rl yx
  obtain ⟨u,hu,cu,sel,no⟩ := send c ((abc_common_height w).mpr ⟨a,b,n,r,l,x,y,point,kl,ck,rl,yx⟩)
  exact within_trans w cu ((abc_order w hu hZ).resolve_right (fun Zu => no (all u hu Zu sel)))

/-- Every positive reciprocal width restricts the heights to at
    most 2u. The same prefix input therefore works for all widths. -/
theorem abc_first_twice (w : rw_marked Q e o f M D P)
    (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o)
    (uu : IntrinsicSum Q u u v) (near : AbcFirstNear Q e o F u c) :
    Within Q e o c v := by
  obtain ⟨g,r,hg,ug,Fg,ru⟩ := near
  have eF := divisor_within w (count_one w) nF ⟨F,hF,am_one_left⟩
  have gr := abc_mul_mono w (count_one w) hg eF (abc_within_self w g) am_one_left Fg
  exact abc_slope_add w (abc_within_self w u) (within_trans w gr ru) ug uu

/-- The comparison already supplied at every scale has a variable
    exponent E with E² < 4N. No assumption about an exceptional start
    enters the proof. -/
def AbcFirstAvailable (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ N, rc_count Q e o N → Smaller Q e o Z N →
        ∃ U V E, rc_count Q e o U ∧ am_mul Q e o U U V ∧
          Smaller Q e o V N ∧ IntrinsicSum Q U U E ∧
          ∀ j F, rc_count Q e o j → Within Q e o j k → rc_count Q e o F →
            (¬ SameRow Q F o) → AbcFirstTrial Q e o E F j N

theorem abc_first_available (w : rw_marked Q e o f M D P) : AbcFirstAvailable Q e o := by
  intro k hk nk
  obtain ⟨Z,hZ,nZ,all⟩ := abc_first_scale w k hk nk
  refine ⟨Z,hZ,nZ,?_⟩
  intro N hN ZN
  obtain ⟨Y,U,V,H,NN,hU,UU,VN,YU,each⟩ := all N hN ZN
  have hY := count_add w hN hN NN
  have eN := abc_smooth_above w (count_one w) hN
    (divisor_within w (count_one w) nZ ⟨Z,hZ,am_one_left⟩) ZN
  have nN := abc_digits_base_live w eN
  obtain ⟨E,UE⟩ := (an_group w).reversible.toProbeSum.total U U
  obtain ⟨L,hL,nn⟩ := cd_mul w hN hN
  obtain ⟨p,LU,_⟩ := abc_power w hL (aq_live w nn nN nN) hU
  have YL : Within Q e o Y L := by
    obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
    exact abc_mul_mono w (rc_succ (count_one w) two) hN (abc_occurrence_succ w eN two)
      (abc_within_self w N) ((ri_double w two).mpr NN) nn
  have Hp := abc_power_mono w hY hL YL YU LU
  obtain ⟨q,Nq,_⟩ := abc_power w hN nN hU
  have NE := rpow_add w Nq Nq UE ((rpow_product w nn Nq Nq).mp LU)
  refine ⟨U,V,E,hU,UU,VN,UE,?_⟩
  intro j F hj jk hF nF
  obtain ⟨x,first⟩ := abc_first_exists w hj hY
  have xH := each j Y x jk (abc_within_self w Y) first
  have pass := (first.2.2 x first.1).mpr (cd_self w first.1)
  refine ⟨x,p,first.1,first.2.1,NE,within_trans w xH Hp,?_⟩
  intro i n hi ret c hc near
  exact (abc_first_motion w first.1).mp pass i n hi ret c hc (abc_first_twice w hF nF NN near)

#print axioms abc_first_polynomial
#print axioms abc_first_twice
#print axioms AbcFirstAvailable
#print axioms abc_first_available
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
