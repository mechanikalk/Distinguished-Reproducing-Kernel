import OPTripleFull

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

/-- Every nonunit dividing prime power satisfies 3a² < n. -/
theorem op_triple_limit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e g)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (nk : ¬ SameRow Q k o) (an : CountDvd Q e o a n)
    (aa : am_mul Q e o a a h) (th : am_mul Q e o t h y) : Smaller Q e o y n := by
  have hn := (count_read_counts w read.2).1
  have ht := rc_succ (rc_succ (count_one w) two) three
  obtain ⟨j,b,m,tj,full,hm,_,bm,free⟩ := op_strip w hp hn read.1
  have ta := (multiplicity_power w hp pow p).1 am_refl
  have tb := (multiplicity_power w hp full p).1 am_refl
  have ha := (tally_input w ta).1
  obtain ⟨hb,nb⟩ := tally_input w tb
  have kj := (multiplicity_power_test w hp tj pow).mp an
  have div := (multiplicity_power_test w hp tb pow).mpr kj
  have ab := divisor_within w ha nb div
  have pb := cd_trans w ((multiplicity_support w hp ta).mpr nk) div
  obtain ⟨q,_,tq⟩ := cd_mul w ht hb
  obtain ⟨r,hr,nr,qr⟩ := op_triple_full w two three four five read odd perfect hp full pb hm bm free tq
  obtain ⟨u,_,bb⟩ := cd_mul w hb hb
  obtain ⟨v,_,ba⟩ := cd_mul w hb ha
  have hu := op_target_bound w ha ab aa ba (op_within_mul w hb ab ba bb)
  obtain ⟨x,_,tu⟩ := cd_mul w ht (count_mul w hb hb bb)
  have yx := op_within_mul w ht hu th tu
  have qb := am_compose w tq bb tu
  obtain ⟨i,hi,br⟩ := cd_mul w hb hr
  have xs : Smaller Q e o x n := ⟨i,hi,aq_live w br nb nr,
    ag_distrib w qr (aq_comm w qb (cd_axis w hb)) br bm⟩
  exact (op_bound w hn (count_mul w ht (count_mul w ha ha aa) th)).resolve_left
      (fun sy => read_no_back w xs (within_trans w sy yx))

#print axioms op_triple_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
