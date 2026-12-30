import OPFocusLength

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


/-- Distinct primes of C, with the length and sum of their
    actual full powers read against one common prime r. -/
def OPFocusRows (Q : X → X → Prop) (e o d r C H : X) : Prop :=
  ∃ l S W, rc_count Q e o l ∧ IntrinsicSum Q l e r ∧ OPRowProduct Q e o S H W ∧
    ∀ q, S q → CountPrime Q e o q ∧ CountDvd Q e o q C ∧
      ∃ j a i b h x, CountMultiplicity Q e o q C j ∧ rpow_at Q e o q j a ∧
        DivisorRead Q e o a i b ∧ rpow_at Q e o r x b ∧ IntrinsicSum Q j e h ∧
        CountPrime Q e o h ∧ (¬ CountDvd Q e o d h) ∧ CountDvd Q e o h l

/-- The prime rows come from the actual scan of C. Their lengths
    can repeat, and even then each full power has its own reading. -/
theorem op_focus_rows {C H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (odd : ¬ CountDvd Q e o d r) (pow : rpow_at Q e o r k a)
    (read : DivisorRead Q e o C c a) (oc : ¬ CountDvd Q e o d C)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e H)
    (many : ¬ OPFew Q e o C h) : OPFocusRows Q e o d r C H := by
  obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
  obtain ⟨S,W,prod,all⟩ := (op_tail_cases w read hh he).resolve_left many
  refine ⟨l,S,W,hl,le,prod,?_⟩
  intro q sq
  obtain ⟨hq,qc⟩ := all q sq
  obtain ⟨j,y,m,i,b,g,u,tj,full,_,_,power,base,_,bu⟩ := op_split_read w hq read
  have ba : CountDvd Q e o b a := ⟨u,(count_read_counts w base.2).2.2,bu⟩
  obtain ⟨x,rb⟩ := op_local_factor w hr pow (count_read_counts w power.2).2.2 ba
  obtain ⟨t,je⟩ := (an_group w).reversible.toProbeSum.total j e
  exact ⟨hq,qc,j,y,i,b,t,x,tj,full,power,rb,je,op_focus_length w two hr odd pow hq
    (fun dq => oc (cd_trans w dq qc)) full power ((multiplicity_support w hq tj).mp qc) ba je hl le⟩

/-- If H is positive the predecessor of r cannot be a power of two. -/
theorem op_focus_predecessor {C H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (nH : ¬ SameRow Q H o)
    (rows : OPFocusRows Q e o d r C H) (ke : IntrinsicSum Q k e r) :
    ∃ h, CountPrime Q e o h ∧ (¬ CountDvd Q e o d h) ∧ CountDvd Q e o h k ∧
      ∀ i, ¬ rpow_at Q e o d i k := by
  obtain ⟨l,S,W,_,le,prod,all⟩ := rows
  obtain ⟨q,sq⟩ := op_crowd_row prod nH
  obtain ⟨_,_,_,_,_,_,h,_,_,_,_,_,_,hh,oh,hl⟩ := all q sq
  have hk := cd_move w hl am_refl (rc_injective w le ke am_refl)
  refine ⟨h,hh,oh,hk,?_⟩
  intro i pow
  have hd := rc_succ (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  exact hh.2.2.1 (op_pure_unit w pd pow hh.1 hk oh)

#print axioms OPFocusRows
#print axioms op_focus_rows
#print axioms op_focus_predecessor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
