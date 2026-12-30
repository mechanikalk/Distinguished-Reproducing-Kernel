import OPResidueSplitPart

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

/-- Separate the full powers that supply r to the sum. Each positive test
    on the remaining sum removes a full power and strictly lowers the count. -/
theorem op_residue_split {R : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (read : DivisorRead Q e o R c s) :
    ∃ Y B i u j v, am_mul Q e o Y B R ∧ DivisorRead Q e o Y i u ∧
      DivisorRead Q e o B j v ∧ am_mul Q e o u v s ∧
      (¬ CountDvd Q e o r u) ∧ OPResiduePart Q e o r B := by
  refine row_count_descent w (fun n => ∀ c s, DivisorRead Q e o n c s →
    ∃ Y B i u j v, am_mul Q e o Y B n ∧ DivisorRead Q e o Y i u ∧
      DivisorRead Q e o B j v ∧ am_mul Q e o u v s ∧
      (¬ CountDvd Q e o r u) ∧ OPResiduePart Q e o r B)
    ?_ (count_read_counts w read.2).1 c s read
  intro n hn ih c s scan
  rcases cd_decide w hr.1 (count_read_counts w scan.2).2.2 with rs|miss
  · obtain ⟨p,k',a',h',b',hp,pn,_,tk',pow',first,rb'⟩ := op_donor w scan hr rs
    obtain ⟨k,a,m,h,b,l,t,tk,pow,am,free,power,base,_,bt⟩ := op_split_read w hp scan
    have eq := rpow_congr w pow' pow am_refl (tally_unique w (hit_weight w p) tk' tk)
    have rb := cd_move w rb' am_refl (divisor_read_unique w first power eq).2
    have ha := (count_read_counts w power.2).1
    have hm := (count_read_counts w base.2).1
    have nae : ¬ SameRow Q a e := fun ae =>
      free (cd_move w pn am_refl (am_congr w am am_one_left ae am_refl))
    have ma := aq_comm w am (cd_axis w hm)
    obtain ⟨Y,B,i,u,j,v,yb,left,right,uv,ru,rest⟩ :=
      ih m hm (cd_drop w hm ha scan.1 ma nae) l t base
    obtain ⟨hy,_,hu⟩ := count_read_counts w left.2
    obtain ⟨hB,_,hv⟩ := count_read_counts w right.2
    have by' := aq_comm w yb (cd_axis w hB)
    have pb : ¬ CountDvd Q e o p B := fun hit => free (cd_trans w hit ⟨Y,hy,by'⟩)
    obtain ⟨N,hN,ab⟩ := cd_mul w ha hB
    obtain ⟨f',v',whole,_⟩ := divisor_read_exists w hN (aq_live w ab power.1 right.1)
    have bv := (op_chain_product w hp pow pb ab power right whole).2
    have ny := am_compose w ab by' am
    have vu := aq_comm w uv (cd_axis w hv)
    have su := am_compose w bv vu bt
    exact ⟨Y,N,i,u,f',v',aq_comm w ny (cd_axis w hy),left,whole,
      aq_comm w su (cd_axis w hu),ru,
      op_residue_part_push w hp pow power rb hB right.1 pb ab rest⟩
  refine ⟨n,e,c,s,e,e,am_one_right w (cd_axis w hn),scan,(readings_unit w).1,
    am_one_right w (cd_axis w (count_read_counts w scan.2).2.2),miss,?_⟩
  rintro q _ _ _ _ hq ⟨l,hl,ql⟩
  exact (hq.2.2.1 (factor_one w hq.1 hl ql).1).elim

#print axioms op_residue_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
