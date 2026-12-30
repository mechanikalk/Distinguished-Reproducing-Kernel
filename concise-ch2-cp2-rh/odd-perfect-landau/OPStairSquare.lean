import OPHexSplit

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

/-- If the reading of an odd square divides a power of p, a
    return of p at that square forces the square to divide the
    square of the return length. Each full power loses at most
    one copy of its base when passed to that length. -/
theorem op_stair_square (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m c v)
    (va : CountDvd Q e o v a) (odd : ¬ CountDvd Q e o d m)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y m)
    (pj : rpow_at Q e o p j z) (ex : IntrinsicSum Q e x z)
    (mx : CountDvd Q e o m x) (jj : am_mul Q e o j j s) : CountDvd Q e o m s := by
  apply op_assemble_square w hy yy base.1 (rpow_count pj) jj
  intro r h A b hr rm th ph hb rb _
  obtain ⟨hA,nA⟩ := tally_input w ((multiplicity_power w hr ph r).1 am_refl)
  obtain ⟨i,W,scan,_,hW,_⟩ := divisor_read_exists w hA nA
  have Wv := op_donor_return w base hr th ph scan (cd_self w hW)
  obtain ⟨t,pt⟩ := op_local_factor w hp pow hW (cd_trans w Wv va)
  have Am := (multiplicity_power_test w hr th ph).mpr
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  obtain ⟨l,hl,Al⟩ := cd_trans w Am mx
  have ze := residue_symm (residue_add_multiple w (count_one w) hA nA hl Al ex)
  obtain ⟨V,_,Wj,Ve⟩ := op_local_iterate w hA nA pj ze pt
  obtain ⟨g,_,ge⟩ := (rc_cases hW).resolve_left (divisor_prefix_live w hA scan.2 nA).2
  obtain ⟨u,hu,ru,nu⟩ := op_sum_predecessor w hr ph scan
    ((multiplicity_support w hr th).mp rm) am_refl ge
  have no : ¬ CountDvd Q e o d r := fun dr => odd (cd_trans w dr rm)
  obtain ⟨q,pb⟩ := op_local_factor w hr ph hb ⟨r,hr.1,aq_comm w rb (cd_axis w hb)⟩
  exact op_return_order w two hr no pb hr.1 hr.2.1 (cd_self w hr.1) hu nu ru
    (an_swap w ge) rb Wj Ve

#print axioms op_stair_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
