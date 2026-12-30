import OPCycleBase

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

/-- All length and predecessor constraints act on the same
    cycle. The last universal clause supplies a second base
    for every block whose sum is r. -/
theorem op_cube_index (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (read : DivisorRead Q e o n c s)
    (odd : ¬ CountDvd Q e o d n) (perfect : IntrinsicSum Q n n s)
    (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n)
    (pp : am_mul Q e o p p a) (ap : am_mul Q e o a p b) (sb : Within Q e o s b) :
    ∃ r k y h g x j u q m i v z f' t', CountPrime Q e o r ∧ rpow_at Q e o r k y ∧
      DivisorRead Q e o y h g ∧ SameRow Q g p ∧ DivisorRead Q e o x j u ∧ SameRow Q u y ∧
      IntrinsicSum Q p e q ∧ IntrinsicSum Q x x q ∧ am_mul Q e o y x m ∧
      am_mul Q e o p m n ∧ OPTwoDonors Q e o r x ∧
      rc_count Q e o i ∧ IntrinsicSum Q i e r ∧ IntrinsicSum Q k e v ∧
      IntrinsicSum Q v e z ∧ am_mul Q e o v v f' ∧ am_mul Q e o r r t' ∧
      CountPrime Q e o v ∧ CongruentCount Q e o i f' e ∧ Smaller Q e o r f' ∧
      ∀ w', OPExactAt Q e o r x w' → CountDvd Q e o w' i ∧ CountDvd Q e o w' z ∧
        ∃ a' b' c' d' j', CountPrime Q e o a' ∧ CountDvd Q e o a' x ∧
          CountMultiplicity Q e o w' x j' ∧ CountMultiplicity Q e o a' x j' ∧
          Smaller Q e o w' a' ∧ rpow_at Q e o a' j' b' ∧
          DivisorRead Q e o b' c' d' ∧ CountDvd Q e o t' d' := by
  obtain ⟨r,k,y,h,g,x,j,u,q,m,hr,pow,first,gp,second,uy,pe,xx,yx,pm,pair⟩ :=
    op_cube_two w two three four read odd perfect hp pn pp ap sb
  have hy := (count_read_counts w first.2).1
  have hx := (count_read_counts w second.2).1
  have nk : ¬ SameRow Q k o := by
    intro ko
    have ye := rpow_congr w pow (rpow_zero (cd_axis w hr.1)) am_refl ko
    exact hp.2.2.1 (am_trans (am_rev gp) (divisor_read_unique w first (readings_unit w).1 ye).2)
  have ry := (multiplicity_support w hr ((multiplicity_power w hr pow r).1 am_refl)).mpr nk
  have rn := cd_trans w (cd_trans w ry ⟨x,hx,yx⟩)
    ⟨p,hp.1,aq_comm w pm (cd_axis w (count_mul w hy hx yx))⟩
  have rd : ¬ CountDvd Q e o r d := by
    rintro ⟨v,hv,rv⟩
    have ve := (factor_two w hr.1 hv two rv).resolve_left hr.2.2.1
    exact odd (cd_move w rn (am_rev (am_congr w rv
      (am_one_right w (cd_axis w hr.1)) am_refl ve)) am_refl)
  obtain ⟨i,hi,ie⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨v,ke⟩ := plus k e
  obtain ⟨z,ve⟩ := plus v e
  have hv := rc_succ (rpow_count pow) ke
  obtain ⟨f',_,vv⟩ := cd_mul w hv hv
  obtain ⟨t',_,rr⟩ := cd_mul w hr.1 hr.1
  obtain ⟨pv,hit,low⟩ := op_cycle_index w hr pow first hp gp second uy pe xx hi ie ke vv
  have xe := (op_cycle_once w two hr rd pow first hp gp hx pe xx rr).1
  have div := cd_move w (cd_self w hy) (am_rev uy) am_refl
  refine ⟨r,k,y,h,g,x,j,u,q,m,i,v,z,f',t',hr,pow,first,gp,second,uy,pe,xx,yx,pm,pair,
    hi,ie,ke,ve,vv,rr,pv,hit,low,?_⟩
  intro w' member
  obtain ⟨wi,wz⟩ := op_cycle_base w hr pow first gp pe xx ke ve ie member
  obtain ⟨hw,wx,j',n',s',u',tj,full,scan,sr⟩ := member
  obtain ⟨a',b',c',d',ha,ax,ta,lt,ab,scan',td⟩ :=
    op_length_repeat w two hr rd pow rr second div xe hw wx tj full scan sr
  exact ⟨wi,wz,a',b',c',d',j',ha,ax,tj,ta,lt,ab,scan',td⟩

#print axioms op_cube_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
