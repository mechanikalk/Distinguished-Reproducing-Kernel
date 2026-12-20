import OPIdempotentDouble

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

/-- The first length and r are two primes in the cycle.
    The square of the length returns to one modulo r−1
    and must strictly exceed r. -/
theorem op_cycle_index (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (first : DivisorRead Q e o a h b) (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (second : DivisorRead Q e o x c s) (sa : SameRow Q s a)
    (pe : IntrinsicSum Q p e n) (dbl : IntrinsicSum Q x x n)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r)
    (ke : IntrinsicSum Q k e g) (gg : am_mul Q e o g g z) :
    CountPrime Q e o g ∧ CongruentCount Q e o l z e ∧ Smaller Q e o r z := by
  have hg := op_exact_length w hr pow first hp bp ke
  have nl : ¬ SameRow Q l o := fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  have hx := (count_read_counts w second.2).1
  obtain ⟨v,_,xx⟩ := cd_mul w hx hx
  obtain ⟨t,_,pp⟩ := cd_mul w hp.1 hp.1
  have dv := cd_move w (cd_self w (count_read_counts w first.2).1) (am_rev sa) am_refl
  have idem := op_idempotent_sum w hr pow hl le second dv xx
  have te := op_idempotent_double w hl nl hx xx idem hp.1 pe dbl pp
  have one := count_one w
  have re := residue_symm (residue_add_multiple w one hl nl one
    (am_one_right w (cd_axis w hl)) (an_swap w le))
  have gb := residue_symm (op_power_residue w hr pow first hl nl re ke)
  have gp := residue_trans w hl gb (residue_of_row w hl nl (count_read_counts w first.2).2.2 bp)
  have ze := residue_trans w hl (residue_mul w hl nl gp gp gg pp) te
  refine ⟨hg,ze,?_⟩
  have hz := count_mul w hg.1 hg.1 gg
  obtain ⟨u,hu,ue⟩ := (rc_cases hz).resolve_left (aq_live w gg hg.2.1 hg.2.1)
  have nu : ¬ SameRow Q u o := by
    intro uo
    have eq := am_rev ((rc_add_zero w uo).mp (an_swap w ue))
    exact hg.2.2.1 (factor_one w hg.1 hg.1 (am_move w gg am_refl am_refl eq)).1
  have lu := residue_gap_dvd w hl hu (an_swap w ue) (residue_symm ze)
  have rz := (op_shift w (an_swap w le) (an_swap w ue)).mpr (divisor_within w hl nu lu)
  apply (op_bound w hz hr.1).resolve_left
  intro zr
  have prod := am_move w gg am_refl am_refl (count_bound_antisymm w zr rz)
  exact (hr.2.2.2 g g hg.1 hg.1 prod).elim hg.2.2.1 hg.2.2.1

#print axioms op_cycle_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
