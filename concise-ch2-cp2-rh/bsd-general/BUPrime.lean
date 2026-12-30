import BULocal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- At the first repetition the whole prime block is the prime itself. -/
theorem bu_at (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (loc : BULocal Q e o A B h p e u) (ru : Aligned Q e u) :
    BUCoeff Q e o A B h p u := by
  have rp := cd_axis w hp.1
  have miss : ¬ CountDvd Q e o p e := by
    rintro ⟨_,hc,pc⟩
    exact hp.2.2.1 (factor_one w hp.1 hc pc).1
  exact bu_push ⟨hp,am_one_live w,rpow_one w rp,count_one w,miss,am_one_right w rp⟩
    loc (bu_start am_refl am_refl) (am_one_right w ru)

/-- The update with displacement minus the grid count reads 1+p−N.
    An omitted prime instead reads zero by the same block argument. -/
theorem bu_prime (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hN : rc_count Q e o N) (read : BUCount Q e o A B p N)
    (keep : ¬ CountDvd Q e o p h) (ep : IntrinsicSum Q e p R) :
    ∃ u, BUCoeff Q e o A B h p u ∧ IntrinsicSum Q N u R := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨z,Nz⟩ := grp.reversible.onto N o
  have rz := am_star_axis w (whole_real w (whole_neg w (.inl hN) Nz))
  have rp := cd_axis w hp.1
  obtain ⟨r,pz⟩ := plus p z
  obtain ⟨T,re⟩ := plus r e
  obtain ⟨u,v,step⟩ := norm_step_total w rz rp e e
  have uT := continuant_first w step pz re
  have NU := az_rotate w (az_rotate w Nz (an_swap w pz) (zero p).1) re (an_swap w ep)
  have one : BQRepeat Q e o p z e u v :=
    fun _ start next => next o e e e u v (start o am_refl) (zero e).1 step
  exact ⟨u,bu_at w hp (.inr ⟨keep,N,z,v,read,Nz,one⟩)
    (am_along (an_sum_axis w (an_sum_axis w rp rz pz) am_unit re) (am_rev uT)),
    (ag_rows w am_refl uT am_refl).mpr NU⟩

theorem bu_omit (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h)) (hp : CountPrime Q e o p)
    (ph : CountDvd Q e o p h) (px : CountDvd Q e o p x)
    (got : BUCoeff Q e o A B h x y) : SameRow Q y o := by
  obtain ⟨_,_,_,_,_,_,loc,_,uv⟩ := bu_strip w law got hp px
  exact (am_zero w uv).mpr (.inl (loc.resolve_right (fun keep => keep.1 ph)).2)

#print axioms bu_at
#print axioms bu_prime
#print axioms bu_omit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
