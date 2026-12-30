import OPTriRepeat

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

/-- An exact reading in the pure remainder has length three.
    At any other length its repeat has a larger prime base,
    so the return law away from three applies to that repeat. -/
theorem op_tri_length_nine {N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (read : DivisorRead Q e o x c s) (sa : CountDvd Q e o s a)
    (tt : am_mul Q e o t t N) (hv : rc_count Q e o v) (tv : am_mul Q e o N v x)
    (cube : rpow_at Q e o v t u) (ue : CongruentCount Q e o r u e)
    (odd : ¬ CountDvd Q e o d x)
    (rule : ∀ l, CountPrime Q e o l → CountDvd Q e o l x → (¬ SameRow Q l t) →
      ∃ g b n, rpow_at Q e o r g b ∧ IntrinsicSum Q r b n ∧ CongruentCount Q e o l n d)
    (hz : CountPrime Q e o z) (zx : CountDvd Q e o z x) (tj : CountMultiplicity Q e o z x j)
    (full : rpow_at Q e o z j y) (power : DivisorRead Q e o y h b) (br : SameRow Q b r) :
    SameRow Q j d := by
  obtain ⟨f',je⟩ := (an_group w).reversible.toProbeSum.total j e
  rcases hs_row_cases w f' t with ft|diff
  · exact rc_injective w je three ft
  obtain ⟨_,l,hl,lx,tl,zl'⟩ := op_tri_repeat w two three hr rd pow read sa
    tt hv tv cube ue hz zx tj je diff
  obtain ⟨i,n,m,h',v',c',d',ti,li,_,_,scan,base,_,vd⟩ := op_split_read w hl read
  have lj := rpow_move w li am_refl (tally_unique w (hit_weight w l) ti tl) am_refl
  have nj := (multiplicity_support w hz tj).mp zx
  have va := cd_trans w (show CountDvd Q e o v' s from ⟨d',(count_read_counts w base.2).2.2,vd⟩) sa
  have rv := op_donor_power_hit w hr pow hl lj scan nj va
  have zl : Smaller Q e o z l := by
    apply (op_bound w hl.1 hz.1).resolve_left
    intro lz
    have vb := (op_exact_monotone w hl hz lz lj full scan power).1
    have low := divisor_within w hr.1 (divisor_prefix_live w (count_read_counts w scan.2).1
      scan.2 scan.1).2 rv
    have vr := count_bound_antisymm w (within_trans w vb
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr br⟩) low
    exact zl' (op_exact_base w hz hl nj full lj power scan am_refl (am_trans br (am_rev vr)))
  have oz : ¬ CountDvd Q e o d z := fun dz => odd (cd_trans w dz zx)
  obtain ⟨f'',five⟩ := (an_group w).reversible.toProbeSum.total t d
  have tz := (op_odd_prime_gap w two three five hz oz).1
  have lt : ¬ SameRow Q l t := fun eq => read_no_back w zl
    (within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩ tz)
  obtain ⟨g,a',n',rg,ra,nd⟩ := rule l hl lx lt
  obtain ⟨i',ri⟩ := op_repeated_power w hr pow (count_read_counts w scan.2).2.2 va
  exact (oz (op_carry_donor w two three hz hl hr full power br lj scan ri zl rg ra nd)).elim

#print axioms op_tri_length_nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
