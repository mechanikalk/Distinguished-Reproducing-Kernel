import OPSharePure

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

/-- One multiplier controls every divisor of the complement
    whose reading divides the removed full power. The multiplier
    and its squared length are fixed before choosing the divisor. -/
theorem op_share_perfect {F G J L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (ff : am_mul Q e o F F G) (ge : IntrinsicSum Q G e J)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (nk : ¬ SameRow Q k o)
    (first : DivisorRead Q e o a h b) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (ke : IntrinsicSum Q k e L) :
    ∃ v z r y, rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ (¬ SameRow Q v e) ∧
      (¬ CountDvd Q e o p v) ∧ Within Q e o J v ∧ am_mul Q e o v a u ∧
      IntrinsicSum Q m m z ∧ am_mul Q e o v b z ∧ am_mul Q e o v L r ∧
      am_mul Q e o r r y ∧ ∀ C i R, CountDvd Q e o C m → DivisorRead Q e o C i R →
        CountDvd Q e o R a → CountDvd Q e o C y := by
  obtain ⟨hm,_,hu⟩ := count_read_counts w base.2
  have pa := (multiplicity_support w hp ((multiplicity_power w hp pow p).1 am_refl)).mpr nk
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp (cd_trans w pa ⟨m,hm,am⟩))
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  obtain ⟨om,miss⟩ := (op_missing_double w two hp pow hm mm am pa free).mp odd
  obtain ⟨v,g,x,gcd,av,hg,ug,pg,xv⟩ := (op_completion w hp pow base am read mm miss).mp perfect
  have hv := gcd.1
  have pv : ¬ CountDvd Q e o p v := fun hit => miss (cd_trans w hit gcd.2.1)
  have nv : ¬ SameRow Q v o := fun vo => pv (cd_zero w hp.1 vo)
  have va := aq_comm w av (cd_axis w hv)
  have ne : ¬ SameRow Q v e := fun ve =>
    op_not_equal_power w two three four read odd perfect hp pow base am free
      (am_congr w va am_one_left ve am_refl)
  have jv := op_fifth_multiplier w two three four five ff ge read odd perfect hp pow pa base am free hv av
  have vb := aq_comm w (op_ratio_test w hp pow first hu hv av hg ug pg xv) (cd_axis w hv)
  obtain ⟨r,hr,vl⟩ := cd_mul w hv (rc_succ (rpow_count pow) ke)
  obtain ⟨y,_,rr⟩ := cd_mul w hr hr
  refine ⟨v,z,r,y,hv,nv,ne,pv,jv,va,mm,vb,vl,rr,?_⟩
  intro C i R cm scan ra
  exact op_share_pure w two hp op' pow first ke hv vb scan (fun dc => om (cd_trans w dc cm))
    ra (cd_add w cm cm mm) vl rr

#print axioms op_share_perfect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
