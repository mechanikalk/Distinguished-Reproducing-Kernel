import OPCycleScale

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

/-- Closing the smaller readings forces perfection, divisibility
    and a strict comparison, with no size hypothesis. -/
theorem op_cycle_close (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (hp : CountPrime Q e o p) (pp : am_mul Q e o p p a) (ap : am_mul Q e o a p b)
    (cycle : OPDivisorCycle Q e o n p) :
    IntrinsicSum Q n n s ∧ CountDvd Q e o p n ∧ Smaller Q e o s b := by
  obtain ⟨r,k,g,h,f',x,j,u,q,m,hr,pow,first,bp,second,ua,pe,xx,ax,pm⟩ := cycle
  obtain ⟨perfect,small⟩ := op_cycle_back w two read odd hp hr pow first bp second ua pe xx ax pm
  have hg := (count_read_counts w first.2).1
  have hx := (count_read_counts w second.2).1
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  obtain ⟨i,qg,_⟩ := am_total w (cd_axis w (rc_succ hp.1 pe)) g
  have xg := aq_comm w ax (cd_axis w hx)
  have mi := ad_right w (an_group w) xx xg xg qg
  have qz := am_move w qg am_refl am_refl ((an_group w).single mi mm)
  exact ⟨perfect,⟨m,count_mul w hg hx ax,pm⟩,(op_cycle_cubes w hp pm ap mm perfect).2
    (op_cycle_high w hg hp small pe qz pp)⟩

/-- The large-prime part of the odd perfection question is
    equivalent to three consecutive divisor readings. -/
theorem op_cycle_exact (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (hp : CountPrime Q e o p) (pp : am_mul Q e o p p a) (ap : am_mul Q e o a p b) :
    (IntrinsicSum Q n n s ∧ CountDvd Q e o p n ∧ Within Q e o s b) ↔
      OPDivisorCycle Q e o n p := by
  constructor
  · rintro ⟨perfect,pn,sb⟩
    exact (op_cycle_cases w two three four read odd perfect hp pn pp ap).resolve_left
      (fun bs => read_no_back w bs sb)
  intro cycle
  obtain ⟨perfect,pn,h,hh,_,sh⟩ := op_cycle_close w two read odd hp pp ap cycle
  exact ⟨perfect,pn,h,hh,sh⟩

#print axioms op_cycle_close
#print axioms op_cycle_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
