import OPLengthPair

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

/-- At a block reading exactly r the second base with the
    same multiplicity must be larger. Its sum contains r². -/
theorem op_length_repeat (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (rr : am_mul Q e o r r t)
    (read : DivisorRead Q e o x c s) (sa : CountDvd Q e o s a)
    (xe : CongruentCount Q e o r x e) (hq : CountPrime Q e o q) (qx : CountDvd Q e o q x)
    (tj : CountMultiplicity Q e o q x j) (full : rpow_at Q e o q j y)
    (power : DivisorRead Q e o y h b) (br : SameRow Q b r) :
    ∃ z n l v, CountPrime Q e o z ∧ CountDvd Q e o z x ∧ CountMultiplicity Q e o z x j ∧
      Smaller Q e o q z ∧ rpow_at Q e o z j n ∧ DivisorRead Q e o n l v ∧ CountDvd Q e o t v := by
  obtain ⟨g,je⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨_,z,hz,zx,tz,diff⟩ := op_length_pair w two hr rd pow read sa xe hq qx tj je
  obtain ⟨i,n,m,l,v,u,p,ti,zi,_,_,scan,base,_,vp⟩ := op_split_read w hz read
  have zj := rpow_move w zi am_refl (tally_unique w (hit_weight w z) ti tz) am_refl
  have nj := (multiplicity_support w hq tj).mp qx
  have hv := (count_read_counts w scan.2).2.2
  have vp' : CountDvd Q e o v s := ⟨p,(count_read_counts w base.2).2.2,vp⟩
  have va := cd_trans w vp' sa
  have rv := op_donor_power_hit w hr pow hz zj scan nj va
  have ne : ¬ SameRow Q v e := by
    intro ve
    obtain ⟨g',hg',prod⟩ := cd_move w rv am_refl ve
    exact hr.2.2.1 (factor_one w hr.1 hg' prod).1
  have vr : ¬ SameRow Q v r := fun eq =>
    diff (op_exact_base w hq hz nj full zj power scan am_refl (am_trans br (am_rev eq)))
  refine ⟨z,n,l,v,hz,zx,tz,?_,zj,scan,(op_pure_twice w hr pow rr hv va ne).resolve_left vr⟩
  apply (op_bound w hz.1 hq.1).resolve_left
  intro zq
  have vb := (op_exact_monotone w hz hq zq zj full scan power).1
  have low := divisor_within w hr.1 (divisor_prefix_live w (count_read_counts w scan.2).1
    scan.2 scan.1).2 rv
  exact vr (count_bound_antisymm w (within_trans w vb
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr br⟩) low)

#print axioms op_length_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
