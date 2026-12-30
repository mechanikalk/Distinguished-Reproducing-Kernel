import AbcFirstLeast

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

/-- A common column exists precisely when the least input stops
    changing. Its own square then supplies a sufficient cutoff. -/
theorem abc_first_fixed (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) :
    AbcColumnUnit Q e o (AbcEarlyHeight Q e o k) ↔
      ∃ x u, rc_count Q e o x ∧ am_mul Q e o x x u ∧
        ∀ j, rc_count Q e o j → Within Q e o u j → AbcFirstInput Q e o k j x := by
  constructor
  · intro one
    obtain ⟨h,hh,_,ceil⟩ := (abc_common_column_iff w _).mp ((abc_column_unit w _).mpr one)
    obtain ⟨x,first⟩ := abc_first_exists w hk hh
    obtain ⟨u,_,xx⟩ := cd_mul w first.1 first.1
    have pass := (abc_first_read w xx).mp ((first.2.2 x first.1).mpr (cd_self w first.1))
    have top : ∀ c, rc_count Q e o c → AbcEarlyHeight Q e o k c → Within Q e o c h := by
      intro c hc hit
      have copy := hit
      obtain ⟨_,_,_,_,_,_,_,ha,hb,na,_,sum,_⟩ := copy
      exact ceil c hc (abc_add_live w ha hb na sum) hit
    refine ⟨x,u,first.1,xx,?_⟩
    intro j _ uj
    refine ⟨first.1,first.2.1,?_⟩
    intro y hy
    refine Iff.trans ?_ (first.2.2 y hy)
    constructor
    · rintro ⟨v,yy,all⟩
      refine ⟨v,yy,?_⟩
      intro c hc ch hit
      have cu := divisor_within w hc (aq_live w xx first.2.1 first.2.1) (pass c hc ch hit)
      exact all c hc (within_trans w cu uj) hit
    rintro ⟨v,yy,all⟩
    exact ⟨v,yy,fun c hc _ hit => all c hc (top c hc hit) hit⟩
  rintro ⟨x,u,hx,xx,fixed⟩
  have hu := count_mul w hx hx xx
  have base := fixed u hu (abc_within_self w u)
  refine ⟨x,hx,base.2.1,?_⟩
  intro i n hi ret c hc _ hit
  have check : ∀ j, AbcFirstInput Q e o k j x → Within Q e o c j → CongruentCount Q e o c e n :=
    fun _ first cj => (abc_first_motion w hx).mp ((first.2.2 x hx).mpr (cd_self w hx))
      i n hi ret c hc cj hit
  rcases abc_order w hu hc with uc|⟨g,hg,_,cg⟩
  · exact check c (fixed c hc uc) (abc_within_self w c)
  exact check u base ⟨g,hg,cg⟩

#print axioms abc_first_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
