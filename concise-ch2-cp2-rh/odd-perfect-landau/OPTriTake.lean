import OPTriQuotient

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

/-- Remove a full square supplying three. The remaining reading
    loses one copy of three, but the endpoint retains every
    prescribed power of three and remains a square. -/
theorem op_tri_take {L N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r) (ne : ¬ SameRow Q r t)
    (tl : rpow_at Q e o t l g) (tg : am_mul Q e o t g n)
    (rk : rpow_at Q e o r k a) (na : am_mul Q e o n a u)
    (base : DivisorRead Q e o m j u) (om : ¬ CountDvd Q e o d m)
    (tn : rpow_at Q e o t L N) (nm : CountDvd Q e o N m) :
    ∃ q x i z h b v c s K A y, CountPrime Q e o q ∧ (¬ CountDvd Q e o d q) ∧
      (¬ SameRow Q q t) ∧ CongruentCount Q e o t q e ∧ CountMultiplicity Q e o q m d ∧
      rpow_at Q e o q d x ∧ am_mul Q e o q q x ∧ DivisorRead Q e o x i z ∧
      rpow_at Q e o r h b ∧ am_mul Q e o t b z ∧ CountDvd Q e o r z ∧
      am_mul Q e o x v m ∧ (¬ CountDvd Q e o q v) ∧ CountDvd Q e o N v ∧
      (¬ CountDvd Q e o d v) ∧ DivisorRead Q e o v c s ∧
      rpow_at Q e o r K A ∧ am_mul Q e o b A a ∧ CountDvd Q e o A a ∧
      am_mul Q e o g A s ∧ rc_count Q e o y ∧ am_mul Q e o y y v := by
  have ht := count_prime_three w two three
  have hd := rc_succ (count_one w) two
  have hg := op_period_power_count w ht.1 tl
  have ha := op_period_power_count w hr.1 rk
  obtain ⟨j',lj⟩ := (an_group w).reversible.toProbeSum.total l e
  have tj := rpow_succ tl lj tg
  have ou := op_tri_odd w two three hr odd tj rk na
  obtain ⟨f',hf,ga⟩ := cd_mul w hg ha
  obtain ⟨q,p,y,h',z',hq,qm,qt,tp,qp,read,tz'⟩ := op_donor w base ht
    ⟨f',hf,op_reassociate w tg ga na⟩
  have oq : ¬ CountDvd Q e o d q := fun dq => om (cd_trans w dq qm)
  obtain ⟨p',x,v,i,z,c,s,tp',full,xv,free,scan,rest,_,zs⟩ := op_split_read w hq base
  have same := rpow_congr w qp full am_refl (tally_unique w (hit_weight w q) tp tp')
  have tz := cd_move w tz' am_refl (divisor_read_unique w read scan same).2
  obtain ⟨hx,_,hz⟩ := count_read_counts w scan.2
  obtain ⟨hv,_,hs⟩ := count_read_counts w rest.2
  have dp := (cd_decide w hd (rpow_count full)).resolve_right
    (fun miss => ou (op_supplies w two base om hq tp' miss))
  obtain ⟨pd,unit,h,b,rh,_,tb,rz,miss⟩ := op_tri_donor w two three hr odd ne hq full scan dp
    tj rk na tz ⟨s,hs,zs⟩
  have sq := rpow_move w full am_refl pd am_refl
  have qq := (rpow_step w (rpow_one w (cd_axis w hq.1)) two).mp sq
  have tx : ¬ CountDvd Q e o t x := fun hit =>
    (multiplicity_support w ht ((multiplicity_power w hq sq t).2 qt)).mp hit am_refl
  have nv := op_power_cancel w ht tn hx hv tx xv nm
  obtain ⟨K,A,rK,bA,Aa,gA⟩ := op_tri_quotient w ht tl tg hr rk na
    (op_period_power_count w hr.1 rh) miss tb hs zs
  have ov : ¬ CountDvd Q e o d v := fun dv => om (cd_trans w dv ⟨x,hx,aq_comm w xv (cd_axis w hv)⟩)
  obtain ⟨y',hy,yy⟩ := (op_square_read w two rest ov).mp (op_tri_odd w two three hr odd tl rK gA)
  exact ⟨q,x,i,z,h,b,v,c,s,K,A,y',hq,oq,qt,unit,tally_move w tp' am_refl pd,sq,qq,
    scan,rh,tb,rz,xv,free,nv,ov,rest,rK,bA,Aa,gA,hy,yy⟩

#print axioms op_tri_take
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
