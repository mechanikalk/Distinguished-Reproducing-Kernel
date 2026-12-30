import OPCrowdBand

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

variable {T : X → X → Prop} {H L W : X}

/-- Repeatedly remove the product of the selected marks.
    A mark missing this product must be a new row. -/
theorem op_crowd_many {A : X → Prop} (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (pow : rpow_at Q e o d h W) (hn : IntrinsicSum Q h e n)
    (choose : ∀ u, rc_count Q e o u → (¬ SameRow Q u o) → Within Q e o u W →
      ∃ p, A p ∧ CountPrime Q e o p ∧ Within Q e o p d ∧ ¬ CountDvd Q e o p u) :
    ∃ S y, OPRowProduct Q e o S n y ∧ ∀ p, S p → A p ∧ CountPrime Q e o p ∧ Within Q e o p d := by
  refine rc_induct (rc_succ hh hn) (fun i => Within Q e o i n →
    ∃ S y, OPRowProduct Q e o S i y ∧ ∀ p, S p → A p ∧ CountPrime Q e o p ∧ Within Q e o p d)
    ?_ ?_ ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  · intro i io _
    exact ⟨fun _ => False,e,fun R start _ => start _ _ _ (fun _ h => h) io am_refl,
      fun _ h => h.elim⟩
  intro i j _ ih ij jn
  have ih' := (op_shift w (an_swap w ij) (an_swap w hn)).mp jn
  obtain ⟨S,u,old,all⟩ := ih (within_trans w ih' ⟨e,count_one w,hn⟩)
  have hu := (op_row_counts w old).2
  have nu := op_delete_live w old (fun p sp => (all p sp).2.1.2.1)
  have lim := op_delete_limit w hd nd old (fun p sp => (all p sp).2.2) ih' pow
  obtain ⟨p,hit,hp,pd,miss⟩ := choose u hu nu lim
  obtain ⟨v,_,pu⟩ := cd_mul w hp.1 hu
  obtain ⟨R,part,sub⟩ := op_crowd_insert
    (A := fun r => A r ∧ CountPrime Q e o r ∧ Within Q e o r d) old hp.1 ⟨hit,hp,pd⟩
      (fun r sr => ⟨all r sr,fun rp => miss
        (cd_move w (op_delete_divides w old r sr) rp am_refl)⟩) ij pu
  exact ⟨R,v,part,sub⟩

/-- A supplier avoiding any product through d^(HL) forces H
    distinct primes sharing one label from the band through L. -/
theorem op_crowd (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o H) (hL : rc_count Q e o L) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (HL : am_mul Q e o H L h) (pow : rpow_at Q e o d h W)
    (resp : ∀ p q q', T p q → SameRow Q q q' → T p q')
    (choose : ∀ u, rc_count Q e o u → (¬ SameRow Q u o) → Within Q e o u W →
      ∃ p q, T p q ∧ CountPrime Q e o p ∧ Within Q e o p d ∧
        OPResidueBand Q e o L q ∧ ¬ CountDvd Q e o p u) :
    ∃ q S v, OPResidueBand Q e o L q ∧ OPRowProduct Q e o S H v ∧ ∀ p, S p → T p q := by
  obtain ⟨n,hn⟩ := (an_group w).reversible.toProbeSum.total h e
  have many := op_crowd_many (A := fun p => ∃ q, OPResidueBand Q e o L q ∧ T p q)
    w hh hd nd pow hn
  obtain ⟨U,y,prod,marks⟩ := many (fun u hu nu lim => by
    obtain ⟨p,q,hit,hp,pd,band,miss⟩ := choose u hu nu lim
    exact ⟨p,⟨q,band,hit⟩,hp,pd,miss⟩)
  obtain ⟨q,S,v,band,part,sub⟩ := op_crowd_band w hH hL HL prod
    ⟨e,count_one w,am_one_live w,hn⟩ resp (fun p up => (marks p up).1)
  exact ⟨q,S,v,band,part,fun p sp => (sub p sp).2⟩

#print axioms op_crowd_many
#print axioms op_crowd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
