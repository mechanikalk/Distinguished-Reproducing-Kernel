import OPShareDescent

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


/-- For each full power of a putative odd perfect count, the same
    multiplier bounds the part with pure reading and the number of
    steps needed to reach it. A single full power supplies the
    other exponent in the comparison k ≤ i + t·x. -/
theorem op_share_limit {L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (nk : ¬ SameRow Q k o)
    (first : DivisorRead Q e o a h b) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (ke : IntrinsicSum Q k e L) :
    ∃ v z r y, rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ (¬ SameRow Q v e) ∧
      (¬ CountDvd Q e o p v) ∧ am_mul Q e o v a u ∧ IntrinsicSum Q m m z ∧
      am_mul Q e o v b z ∧ am_mul Q e o v L r ∧ am_mul Q e o r r y ∧
      (∃ Z, rpow_at Q e o d v Z ∧ Within Q e o v Z) ∧
      ∀ t Z, rpow_at Q e o d t Z → Within Q e o v Z →
        ∃ C h U i x g l D', CountDvd Q e o C m ∧ DivisorRead Q e o C h U ∧
          CountDvd Q e o U a ∧ rpow_at Q e o p i U ∧ CountDvd Q e o C y ∧
          IntrinsicSum Q C C D' ∧ Within Q e o U D' ∧ rc_count Q e o x ∧
          OPShareSource Q e o p m v x ∧ am_mul Q e o t x g ∧ IntrinsicSum Q i g l ∧
          Within Q e o k l := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  obtain ⟨F,five⟩ := plus l e
  have hF := rc_succ (rc_succ (rc_succ hd three) four) five
  obtain ⟨G,_,ff⟩ := cd_mul w hF hF
  obtain ⟨J,ge⟩ := plus G e
  obtain ⟨v,z,r,y,hv,nv,ne,pv,_,va,mm,vb,vl,rr,pure⟩ :=
    op_share_perfect w two three four five ff ge read odd perfect hp pow nk first base am free ke
  obtain ⟨Z,_,dv,_⟩ := rpow_total w (cd_axis w hd) hv
  have cover := op_pow_covers w hd ⟨e,count_one w,am_one_live w,two⟩ dv
  refine ⟨v,z,r,y,hv,nv,ne,pv,va,mm,vb,vl,rr,⟨Z,dv,cover⟩,?_⟩
  intro t Z dt low
  obtain ⟨C,h,U,i,x,g,l,cm,scan,ua,pi,hx,src,tx,ig,kl,limit⟩ :=
    op_share_descent w two hp pow hv pv base va dt low
  obtain ⟨D',cc⟩ := plus C C
  exact ⟨C,h,U,i,x,g,l,D',cm,scan,ua,pi,pure C h U cm scan ua,cc,
    limit z D' mm cc (op_within_mul w hv (op_sum_bound w first) va vb),hx,
    src.resolve_left (fun h => ne h.1),tx,ig,kl⟩

#print axioms op_share_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
