import AbcReturnMaximum
import AbcNormLaws
import AbcTurnUniform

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

/-- On a selected square reached by some full return, it suffices
    to retain just its root. This test does not inspect either leg. -/
def AbcReturnSquares (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ n, AbcFullReturn Q e o n ∧
      ∀ z c, rc_count Q e o z → am_mul Q e o z z c → AbcEarlyHeight Q e o k c →
        TurnRoot Q e o c → CountDvd Q e o z n

theorem abc_return_square_selected (w : rw_marked Q e o f M D P)
    (test : AbcReturnSelected Q e o) : AbcReturnSquares Q e o := by
  intro k hk nk
  obtain ⟨n,ret,all⟩ := test k hk nk
  refine ⟨n,ret,?_⟩
  intro z c hz zz hit root
  obtain ⟨m,out,cm⟩ := (abc_return_root w).mp root
  exact cd_trans w (show CountDvd Q e o z c from ⟨z,hz,zz⟩) (all c m hit out cm)

/-- The root divides the first input at the height itself. Its
    occurrence in some full return puts it in the greatest overlap. -/
theorem abc_return_square_all (w : rw_marked Q e o f M D P)
    (test : AbcReturnAll Q e o) : AbcReturnSquares Q e o := by
  intro k hk nk
  obtain ⟨n,ret,all⟩ := test k hk nk
  refine ⟨n,ret,?_⟩
  intro z c hz zz hit root
  have hc := count_mul w hz hz zz
  obtain ⟨x,first⟩ := abc_first_exists w hk hc
  obtain ⟨g,gcd⟩ := count_gcd w first.1 (abc_return_positive w ret).1
  have part := all c hc x g first gcd
  obtain ⟨b,xx,pass⟩ := (first.2.2 x first.1).mpr (cd_self w first.1)
  have cb := pass c hc (abc_within_self w c) hit
  obtain ⟨_,_,_,_,_,_,_,ha,hb,na,_,sum,_⟩ := hit
  have nz : ¬ SameRow Q z o :=
    fun zo => abc_add_live w ha hb na sum ((am_zero w zz).mpr (.inl zo))
  have zx := abc_fan_root w hz nz first.1 first.2.1 zz xx cb
  obtain ⟨m,out,cm⟩ := (abc_return_root w).mp root
  have zm := cd_trans w (show CountDvd Q e o z c from ⟨z,hz,zz⟩) cm
  have zg := part.2.2.2 z hz zx ((abc_return_root w).mpr ⟨m,out,zm⟩)
  exact cd_trans w zg gcd.2.2.1

/-- For a primitive sum of squares, the norm already supplies a
    root of minus one modulo the whole height. Thus an exceptional
    height divides n squared. The coefficient is chosen first. -/
theorem abc_return_right (w : rw_marked Q e o f M D P)
    (test : AbcReturnSquares Q e o) : AbcRightBound Q e o := by
  intro p hp np
  obtain ⟨n,ret,all⟩ := test p hp np
  obtain ⟨hn,nn⟩ := abc_return_positive w ret
  obtain ⟨u,hu,sq⟩ := cd_mul w hn hn
  obtain ⟨d,up,hd,nd,_⟩ := abc_power w hu (aq_live w sq nn nn) hp
  refine ⟨d,hd,nd,?_⟩
  rintro i j c m r a b z point legs x y t ⟨cp,⟨l,pl,rl⟩,dy⟩
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  have hx := abc_power_count w hc cp
  have hy := abc_power_count w hr rl
  have nt := aq_live w dy nd (abc_power_live w hr nr rl)
  rcases abc_order w hx hy with xy|yx
  · exact within_trans w xy (divisor_within w hy nt ⟨d,hd,aq_comm w dy (cd_axis w hy)⟩)
  have root := abc_norm_root w point legs
  obtain ⟨_,_,hz,_,_,zz⟩ := legs
  have zn := all z c hz zz ((abc_common_height w).mpr ⟨i,j,m,r,l,x,y,point,pl,cp,rl,yx⟩) root
  have cu := divisor_within w hc (aq_live w sq nn nn) (abc_dvd_product w zn zn zz sq)
  exact within_trans w (abc_power_mono w hc hu cu cp up) (divisor_within w hd nt ⟨y,hy,dy⟩)

theorem abc_return_iff (w : rw_marked Q e o f M D P) :
    (AbcUniform Q e o ↔ AbcReturnSelected Q e o) ∧
    (AbcUniform Q e o ↔ AbcReturnSquares Q e o) ∧
    (AbcUniform Q e o ↔ AbcReturnAll Q e o) := by
  have back : AbcReturnSquares Q e o → AbcUniform Q e o :=
    fun test => (abc_right_equiv w).mpr (abc_return_right w test)
  exact ⟨⟨abc_return_selected w,fun test => back (abc_return_square_selected w test)⟩,
    ⟨fun bound => abc_return_square_selected w (abc_return_selected w bound),back⟩,
    ⟨abc_return_all w,fun test => back (abc_return_square_all w test)⟩⟩

#print axioms AbcReturnSquares
#print axioms abc_return_square_selected
#print axioms abc_return_square_all
#print axioms abc_return_right
#print axioms abc_return_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
