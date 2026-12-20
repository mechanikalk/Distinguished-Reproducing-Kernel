import AbcLiftExcess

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

variable {A B R V E : X}

/-- Read every prime at E, d and q, including the zeros. The only
    primes that survive in E are new ones whose multiplicities in q
    exceed those in d by more than one. -/
theorem abc_lift_tally (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e h)
    (hi : rc_count Q e o i) (ii : IntrinsicSum Q i i t) (td : IntrinsicSum Q t e d)
    (data : AbcRaisedData Q e o a b c r t d x y z m s q R u g A B v V)
    (ex : AbcLiftExcess Q e o g d E) (hp : CountPrime Q e o p) :
    ∃ j k l L, CountMultiplicity Q e o p E j ∧ CountMultiplicity Q e o p d k ∧
      CountMultiplicity Q e o p q l ∧ IntrinsicSum Q k e L ∧
      (CountDvd Q e o p c → SameRow Q k l) ∧
      ((SameRow Q j o ∧ Within Q e o l L) ∨
        ((¬ SameRow Q j o) ∧ (¬ CountDvd Q e o p c) ∧ CountDvd Q e o p u ∧
          IntrinsicSum Q L j l)) := by
  obtain ⟨fresh,single⟩ := abc_lift_new w point data hp
  obtain ⟨ad,bd,out,_,nq,cq,_,hu,_,hg,ug,_⟩ := data
  have hd := rpow_count ad
  have nd := roc_live w (count_add w hi hi ii) td
  have ng := fun go => nq ((am_zero w ug).mpr (.inr go))
  have nu := fun uo => nq ((am_zero w ug).mpr (.inl uo))
  obtain ⟨j,k,b',Ej,dk,gb,choice⟩ := abc_lift_difference w hg ng hd nd ex hp
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨L,kL⟩ := plus k e
  have old {l : X} (ql : CountMultiplicity Q e o p q l)
      (pc : CountDvd Q e o p c) : SameRow Q k l := by
    obtain ⟨I,dI,qI⟩ := abc_lift_count w point two hd nd
      ((abc_lift_parity w two hd).mpr ⟨i,t,hi,ii,td⟩) ad bd out.2.2.2.2.2.1 cq hp pc
    exact am_trans (tally_unique w (hit_weight w p) dk dI) (tally_unique w (hit_weight w p) qI ql)
  have gu := aq_comm w ug (cd_axis w hg)
  rcases cd_decide w hp.1 hu with pu|miss
  · obtain ⟨l,bl⟩ := plus b' e
    have ql := tally_product w gb (single pu) gu bl
    refine ⟨j,k,l,L,Ej,dk,ql,kL,old ql,?_⟩
    rcases choice with ⟨jo,bk⟩|⟨nj,kj⟩
    · exact .inl ⟨jo,abc_slope_add w bk (abc_within_self w e) bl kL⟩
    exact .inr ⟨nj,(fresh.mp pu).2,pu,an_swap w ((rc_add_step w kL (an_swap w kj)).mpr bl)⟩
  have ql := tally_product w gb (abc_lift_miss w hp hu nu miss) gu
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) b').2
  refine ⟨j,k,b',L,Ej,dk,ql,kL,old ql,?_⟩
  rcases choice with ⟨jo,bk⟩|⟨nj,kj⟩
  · exact .inl ⟨jo,within_trans w bk ⟨e,count_one w,kL⟩⟩
  have hj := tally_output w (hit_weight w p) Ej
  have nb := abc_add_live w hj (tally_output w (hit_weight w p) dk) nj (an_swap w kj)
  have pq := (multiplicity_support w hp ql).mpr nb
  have pc := (cd_decide w hp.1 (abc_positive w point).1).resolve_right
    (fun neg => miss (fresh.mpr ⟨pq,neg⟩))
  have kb : Smaller Q e o k b' := ⟨j,hj,nj,kj⟩
  exact (read_no_back w kb ⟨o,rc_null am_refl,
    (rc_add_zero w am_refl).mpr (am_rev (old ql pc))⟩).elim

#print axioms abc_lift_tally
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
