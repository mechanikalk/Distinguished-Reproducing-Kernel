import OPReturnOnce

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

/-- For a nontrivial power with a reading dividing a pure power
    of r there are two possibilities. Its sum is r, or the power
    returns to one modulo r² at a length prime to r. -/
theorem op_donor_period (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (rd : ¬ CountDvd Q e o r d) (pow : rpow_at Q e o r k a)
    (rr : am_mul Q e o r r p) (hq : CountPrime Q e o q)
    (full : rpow_at Q e o q j y) (scan : DivisorRead Q e o y h b)
    (ne : ¬ SameRow Q y e) (ba : CountDvd Q e o b a) :
    SameRow Q b r ∨ OPFreePeriod Q e o r p y := by
  obtain ⟨hy,_,hb⟩ := count_read_counts w scan.2
  have hp := count_mul w hr.1 hr.1 rr
  have np := aq_live w rr hr.2.1 hr.2.1
  have be : ¬ SameRow Q b e := by
    intro eq
    obtain ⟨u,hu,ue⟩ := (rc_cases hy).resolve_left scan.1
    exact ne (count_bound_antisymm w (within_trans w (op_sum_bound w scan)
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩) ⟨u,hu,an_swap w ue⟩)
  rcases op_pure_twice w hr pow rr hb ba be with same|pb
  · exact .inl same
  obtain ⟨n,jn⟩ := (an_group w).reversible.toProbeSum.total j e
  have rn := op_donor_length_free w two hr rd pow hq full scan jn ba
  obtain ⟨l,hl,le⟩ := (rc_cases hq.1).resolve_left hq.2.1
  obtain ⟨z,_,qy⟩ := cd_mul w hq.1 hy
  obtain ⟨u,_,lb⟩ := cd_mul w hl hb
  obtain ⟨v,hv,pv⟩ := cd_trans w pb ⟨l,hl,aq_comm w lb (cd_axis w hb)⟩
  have ze := residue_symm (residue_add_multiple w (count_one w) hp np hv pv
    (an_swap w (op_geometric w hq full scan le qy lb)))
  obtain ⟨g,yn,ge⟩ := op_period_swap w hp np full (rpow_succ full jn qy) ze
  exact .inr ⟨n,g,rn,yn,ge⟩

#print axioms op_donor_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
