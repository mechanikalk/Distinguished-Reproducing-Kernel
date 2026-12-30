import AbcFreshStep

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

variable {E N U B C V S : X}

/-- Names for the six products and sums used on both sides of a step. -/
def AbcChainBase (Q : X → X → Prop) (e o d a h E N m : X) : Prop :=
  IntrinsicSum Q e e d ∧ IntrinsicSum Q d e a ∧ am_mul Q e o d d h ∧
    am_mul Q e o d h E ∧ am_mul Q e o a a N ∧ am_mul Q e o d a m

def AbcStage (Q : X → X → Prop) (e o d h E N i u b c v s : X) : Prop :=
  AbcOddPart Q e o d E N i u b c v ∧ CountDvd Q e o h b ∧ AbcRadical Q e o v s ∧
    ∃ j, CountLength Q e o s j ∧ Within Q e o i j

theorem abc_stage_exists (w : rw_marked Q e o f M D P)
    (base : AbcChainBase Q e o d a h E N m) (hi : rc_count Q e o i) :
    ∃ u b c v s, AbcStage Q e o d h E N i u b c v s := by
  obtain ⟨two,three,dd,dh,tt,_⟩ := base
  obtain ⟨u,b,c,v,s,j,part,even,rad,len,ij⟩ := abc_chain_length w two three dd dh tt hi
  exact ⟨u,b,c,v,s,part,even,rad,j,len,ij⟩

theorem abc_stage_start (w : rw_marked Q e o f M D P)
    (base : AbcChainBase Q e o d a h E N m) (io : SameRow Q i o)
    (stage : AbcStage Q e o d h E N i u b c v s) :
    SameRow Q v e ∧ SameRow Q s e := by
  obtain ⟨two,three,dd,dh,tt,_⟩ := base
  have prime := abc_leg_two_prime w two
  have hd := prime.1
  have nd := prime.2.1
  have hE := count_mul w hd (count_mul w hd hd dd) dh
  have nE := aq_live w dh nd (aq_live w dd nd nd)
  have ha := rc_succ hd three
  have hN := count_mul w ha ha tt
  have odd : ¬ CountDvd Q e o d e := by
    rintro ⟨q,hq,dq⟩
    exact prime.2.2.1 (factor_one w hd hq dq).1
  have mult := am_one_right w (cd_axis w hE)
  have start : AbcOddPart Q e o d E N i e E N e :=
    ⟨rpow_null (cd_axis w hd) io am_refl,rpow_one w (cd_axis w hN),count_one w,
      am_one_live w,odd,abc_odd_start w two three dd dh tt,E,mult,mult⟩
  have ve := (abc_odd_unique w hd nd nE stage.1 start am_refl).2.2.2
  refine ⟨ve,abc_radical_unique w stage.2.2.1 ⟨count_one w,?_⟩ ve⟩
  intro t ht
  exact ⟨fun et _ _ _ _ pe => cd_trans w pe et,fun _ => ⟨t,ht,am_one_left⟩⟩

/-- Independently obtained descriptions of successive heights determine
    the exact multiplier on each of the two odd rows. -/
theorem abc_stage_step (w : rw_marked Q e o f M D P)
    (base : AbcChainBase Q e o d a h E N m)
    (stage : AbcStage Q e o d h E N i u b c v s) (ij : IntrinsicSum Q i e j)
    (next : AbcStage Q e o d h E N j U B C V S) :
    ∃ t r, AbcFresh Q e o d N i t ∧ (¬ SameRow Q t o) ∧ (¬ SameRow Q t e) ∧
      (¬ CountDvd Q e o d t) ∧ CountCoprime Q e o b t ∧ CountCoprime Q e o v t ∧
      am_mul Q e o v t V ∧ AbcRadical Q e o t r ∧ am_mul Q e o s r S ∧
      am_mul Q e o c c C ∧ Within Q e o t c := by
  obtain ⟨two,three,dd,dh,tt,_⟩ := base
  have prime := abc_leg_two_prime w two
  have hd := prime.1
  have nd := prime.2.1
  have hE := count_mul w hd (count_mul w hd hd dd) dh
  have nE := aq_live w dh nd (aq_live w dd nd nd)
  have ha := rc_succ hd three
  have hN := count_mul w ha ha tt
  obtain ⟨t,fresh,nt,ne,cop,vt,prod,cc,tc⟩ :=
    abc_fresh_step w two dd hE nE hN stage.1 stage.2.1 ij next.1
  have db := cd_trans w (show CountDvd Q e o d h from ⟨d,hd,dd⟩) stage.2.1
  have odd : ¬ CountDvd Q e o d t := fun dt => prime.2.2.1 (cop d hd db dt)
  obtain ⟨r,rad⟩ := abc_radical_exists w fresh.1 nt
  obtain ⟨x,_,sr⟩ := cd_mul w stage.2.2.1.1 rad.1
  have Vx := abc_radical_mul w stage.1.2.2.1 stage.1.2.2.2.1 fresh.1 nt vt
    prod stage.2.2.1 rad sr
  have xS := abc_radical_unique w Vx next.2.2.1 am_refl
  exact ⟨t,r,fresh,nt,ne,odd,cop,vt,prod,rad,am_move w sr am_refl am_refl xS,cc,tc⟩

#print axioms AbcChainBase
#print axioms AbcStage
#print axioms abc_stage_exists
#print axioms abc_stage_start
#print axioms abc_stage_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
