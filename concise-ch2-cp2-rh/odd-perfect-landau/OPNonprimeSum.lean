import OPRootOrder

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

/-- The endpoint itself contributes to the divisor sum. If the sum
    is the unit, this positive contribution must be the entire unit. -/
theorem op_unit_read (w : rw_marked Q e o f M D P)
    (read : DivisorRead Q e o n c s) (se : SameRow Q s e) : SameRow Q n e := by
  have hn := (count_read_counts w read.2).1
  obtain ⟨a,j,u,v,old,_,un,vs⟩ := op_before w read.2 hn read.1
    (fun _ ny => cd_move w (cd_self w hn) ny am_refl)
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have nv : Within Q e o n v := ⟨u,(count_read_counts w old).2.2,an_swap w un⟩
  obtain ⟨r,hr,nr⟩ := within_trans w nv vs
  rcases count_partition w hn hr ((ag_rows w am_refl am_refl se).mp nr) with ⟨no,_⟩|⟨ne,_⟩
  · exact (read.1 no).elim
  exact ne

/-- Distinct prime divisors force both sides of the full power split
    to have nonunit divisor sums. Their product cannot be prime. -/
theorem op_nonprime_sum (w : rw_marked Q e o f M D P)
    (read : DivisorRead Q e o n c s) (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n)
    (hq : CountPrime Q e o q) (qn : CountDvd Q e o q n) (qp : ¬ SameRow Q q p) :
    ¬ CountPrime Q e o s := by
  intro prime
  obtain ⟨k,a,m,h,b,j,u,_,pow,am,free,power,base,_,bu⟩ := op_split_read w hp read
  have hb := (count_read_counts w power.2).2.2
  have hu := (count_read_counts w base.2).2.2
  rcases prime.2.2.2 b u hb hu bu with be|ue
  · have nm := am_congr w am am_one_left (op_unit_read w power be) am_refl
    exact free (cd_move w pn am_refl nm)
  have na := am_congr w am (am_one_right w (ad_axis w am)) am_refl (op_unit_read w base ue)
  have miss := (multiplicity_power w hp pow q).2 (fun pq => qp (am_rev pq))
  exact (multiplicity_support w hq miss).mp (cd_move w qn am_refl na) am_refl

#print axioms op_unit_read
#print axioms op_nonprime_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
