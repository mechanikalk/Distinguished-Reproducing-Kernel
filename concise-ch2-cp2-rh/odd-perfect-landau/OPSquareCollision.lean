import OPSquarePred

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

/-- A reading of one modulo q gives zy congruent to z.
    The distinct prime base cancels. If y is a square, the
    predecessor or the successor of its root contains q. -/
theorem op_square_collision (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (hz : CountPrime Q e o z) (diff : ¬ SameRow Q q z)
    (power : rpow_at Q e o z j y) (scan : DivisorRead Q e o y h b)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e b) (ql : CountDvd Q e o q l)
    (hu : rc_count Q e o u) (uu : am_mul Q e o u u y) (ue : IntrinsicSum Q u e v) :
    CongruentCount Q e o q u e ∨ CountDvd Q e o q v := by
  have one := count_one w
  have hy := (count_read_counts w scan.2).1
  have free : ¬ CountDvd Q e o q z := by
    rintro ⟨d,hd,qd⟩
    have de := (hz.2.2.2 q d hq.1 hd qd).resolve_left hq.2.2.1
    exact diff (am_rev (am_congr w qd (am_one_right w (cd_axis w hq.1)) am_refl de))
  obtain ⟨i,hi,qi⟩ := ql
  have be := residue_symm (residue_add_multiple w one hq.1 hq.2.1 hi qi (an_swap w le))
  obtain ⟨m,hm,me⟩ := (rc_cases hz.1).resolve_left hz.2.1
  obtain ⟨a,_,zy⟩ := cd_mul w hz.1 hy
  obtain ⟨c,_,mb⟩ := cd_mul w hm (rc_succ hl le)
  have ce := op_geometric w hz power scan me zy mb
  have cm := residue_mul_right w hq.1 hq.2.1 be hm (aq_comm w mb (cd_axis w (rc_succ hl le))) am_one_left
  have az := residue_add_right w hq.1 hq.2.1 cm one ce me
  have ye := op_residue_cancel w hq hz.1 free hy one zy (am_one_right w (cd_axis w hz.1)) az
  have nu : ¬ SameRow Q u o := fun uo => scan.1 ((am_zero w uu).mpr (.inl uo))
  obtain ⟨s,hs,se⟩ := (rc_cases hu).resolve_left nu
  rcases fixed_unit_factors w hq hs se ue uu ye with ⟨k,hk,qk⟩|qv
  · exact .inl (residue_symm (residue_add_multiple w one hq.1 hq.2.1 hk qk (an_swap w se)))
  exact .inr qv

#print axioms op_square_collision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
