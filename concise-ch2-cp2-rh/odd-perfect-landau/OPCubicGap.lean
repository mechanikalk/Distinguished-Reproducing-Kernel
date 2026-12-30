import OPExactLandau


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


/-- Write p=A+B. The geometric reading gives rB+1=p. The gap
    between A(p+1) and p² is therefore Bp−A, positive since Bp
    reaches p, and scaling it by C ≤ r still leaves it below p². -/
theorem op_cubic_gap {A C : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k A) (nk : ¬ SameRow Q k o)
    (power : DivisorRead Q e o A i b) (bp : SameRow Q b p)
    (hp : CountPrime Q e o p) (pe : IntrinsicSum Q p e q)
    (hC : rc_count Q e o C) (cr : Within Q e o C r)
    (pp : am_mul Q e o p p a) (aq : am_mul Q e o A q x) :
    ∃ y z, rc_count Q e o y ∧ (¬ SameRow Q y o) ∧ IntrinsicSum Q x y a ∧
      am_mul Q e o C y z ∧ Smaller Q e o z a := by
  have law := an_group w
  obtain ⟨hA,_,hb⟩ := count_read_counts w power.2
  obtain ⟨B,hB,nB,ab⟩ := (op_repeated_scan w hr pow power).1 nk
  have sum := (ag_rows w am_refl am_refl bp).mp ab
  obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
  obtain ⟨u,_,lb⟩ := cd_mul w hl hb
  obtain ⟨v,_,ra⟩ := cd_mul w hr.1 hA
  obtain ⟨j,_,rB⟩ := cd_mul w hr.1 hB
  obtain ⟨s,_,rp⟩ := cd_mul w hr.1 hp.1
  have ue := op_geometric w hr pow power le ra lb
  have up := ad_right w law le (am_move w lb am_refl bp am_refl) am_one_left rp
  have vj := ag_distrib w sum ra rB rp
  obtain ⟨g,ej⟩ := law.reversible.toProbeSum.total e j
  have gp := law.cancel (az_rotate w ue ej vj) up am_refl
  have je := (ag_rows w am_refl am_refl gp).mp (an_swap w ej)
  obtain ⟨m,hm,Bp⟩ := cd_mul w hB hp.1
  have pm := op_isolate_gap w hB nB hp.1 Bp
  obtain ⟨y,hy,ny,ay⟩ := (op_bound w hm hA).resolve_left
    (fun ma => read_no_back w ⟨B,hB,nB,sum⟩ (within_trans w pm ma))
  obtain ⟨n,_,Ap⟩ := cd_mul w hA hp.1
  have xy := bezout_translate w ay (ag_distrib w pe Ap (am_one_right w (cd_axis w hA)) aq)
    (ad_right w law sum Ap Bp pp)
  obtain ⟨z,hz,cy⟩ := cd_mul w hC hy
  obtain ⟨t,_,rm⟩ := cd_mul w hr.1 hm
  have zt := op_mul_limits w hr.1 hy cr ⟨A,hA,an_swap w ay⟩ cy rm
  have tp := ad_right w law je (am_compose w rB Bp rm) am_one_left pp
  exact ⟨y,z,hy,ny,xy,cy,op_limit_strict w hz (count_mul w hp.1 hp.1 pp) zt ⟨p,hp.1,hp.2.1,tp⟩⟩

#print axioms op_cubic_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
