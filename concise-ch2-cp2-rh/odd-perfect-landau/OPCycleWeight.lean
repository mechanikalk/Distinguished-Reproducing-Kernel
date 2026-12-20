import OPWeightOrder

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

/-- A correction agreeing with the denominator modulo r
    overshoots it by a positive multiple of r. -/
theorem op_weight_gap (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e i) (hr : CountPrime Q e o r)
    (odd : ¬ CountDvd Q e o i x) (scan : OPWeightScan Q e o r x d u)
    (rd : ¬ CountDvd Q e o r d) (uu : IntrinsicSum Q u u v)
    (dv : CongruentCount Q e o r d v) :
    ∃ l b, rc_count Q e o l ∧ (¬ SameRow Q l o) ∧
      am_mul Q e o r l b ∧ IntrinsicSum Q d b v ∧ Within Q e o r b := by
  obtain ⟨_,hu,order⟩ := op_weight_order w two odd scan
  have nu : ¬ SameRow Q u o := by
    intro uo
    have vo := am_trans (am_rev ((rc_add_zero w uo).mp uu)) uo
    exact rd (residue_dvd_transport w hr.1 (residue_symm dv) (cd_zero w hr.1 vo))
  obtain ⟨g,hg,dg⟩ := order.resolve_left nu
  obtain ⟨b,gu⟩ := (an_group w).reversible.toProbeSum.total g u
  have hb := count_add w hg hu gu
  have nb : ¬ SameRow Q b o := fun bo => nu (ro_proper w (roc_nonnegative w hg)
    (roc_nonnegative w hu) ((ag_rows w am_refl am_refl bo).mp gu)).2
  have db := az_rotate w dg gu uu
  have rb := residue_gap_dvd w hr.1 hb db dv
  obtain ⟨l,hl,rl⟩ := id rb
  exact ⟨l,b,hl,fun lo => nb ((am_zero w rl).mpr (.inr lo)),rl,db,divisor_within w hr.1 nb rb⟩

/-- Compare both readings of the same power of the endpoint.
    The excess 2u−d is a positive multiple of r for every order
    in which the full prime powers can be removed. -/
theorem op_cycle_weight (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e i) (hr : CountPrime Q e o r) (ri : ¬ CountDvd Q e o r i)
    (pow : rpow_at Q e o r k a) (first : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (second : DivisorRead Q e o x c s) (sa : SameRow Q s a)
    (pe : IntrinsicSum Q p e n) (xx : IntrinsicSum Q x x n)
    (odd : ¬ CountDvd Q e o i x) (scan : OPWeightScan Q e o r x d u)
    (uu : IntrinsicSum Q u u v) :
    (¬ CountDvd Q e o r d) ∧ CongruentCount Q e o r d v ∧
    ∃ l z, rc_count Q e o l ∧ (¬ SameRow Q l o) ∧ am_mul Q e o r l z ∧
      IntrinsicSum Q d z v ∧ Within Q e o r z := by
  obtain ⟨hx,_,hs⟩ := count_read_counts w second.2
  obtain ⟨t,_,rr⟩ := cd_mul w hr.1 hr.1
  obtain ⟨hd,rd,hu,l,k',a',hl,free,dl,ul,sig⟩ :=
    op_weight_correction w two hr ri pow rr second (cd_move w (cd_self w hs) am_refl sa) scan
  obtain ⟨g,s',p',hg,rg,eg,hs',se,rs,gg⟩ :=
    op_cycle_coefficient w two hr ri pow first hp bp hx second.1 pe xx
  have dv := op_correction_compare w hr rr hg rg eg hs' se rs gg hd hu uu hl free dl ul sig
  exact ⟨rd,dv,op_weight_gap w two hr odd scan rd uu dv⟩

#print axioms op_weight_gap
#print axioms op_cycle_weight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
