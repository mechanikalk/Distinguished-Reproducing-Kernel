import OPTrioPower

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

/-- Lift one root at h in the two ways supplied by c.
    The larger lift reflects to a third root. An identification
    with either lift would make h divide twice the larger lift,
    hence the lift itself, which is impossible. -/
theorem op_trio_lift (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (ne : ¬ SameRow Q h e)
    (oh : ¬ CountDvd Q e o d h) (root : OPForkRoot Q e o h u)
    (hc : CountPrime Q e o c) (oc : ¬ CountDvd Q e o d c) (turn : TurnRoot Q e o c)
    (hcM : am_mul Q e o h c m) (cop : CountCoprime Q e o h c) :
    ∃ x y z g, OPForkRoot Q e o m x ∧ OPForkRoot Q e o m y ∧ OPForkRoot Q e o m z ∧
      (¬ SameRow Q z o) ∧ IntrinsicSum Q z x m ∧ rc_count Q e o g ∧
      (¬ SameRow Q g o) ∧ IntrinsicSum Q y g x ∧ CountDvd Q e o h g ∧
      (¬ SameRow Q y x) ∧ (¬ SameRow Q z x) ∧ (¬ SameRow Q z y) := by
  have both := op_fork_step w two hh nh hc oc turn hcM cop
  obtain ⟨x,y,g,hx,hy,hg,yg,hgap,diff⟩ :
      ∃ x y g, OPForkRoot Q e o m x ∧ OPForkRoot Q e o m y ∧ rc_count Q e o g ∧
        IntrinsicSum Q y g x ∧ CountDvd Q e o h g ∧ ¬ SameRow Q y x := by
    obtain ⟨a,b,ha,hb,au,bu,ab,_⟩ := both.2.2.2 u root
    have eq := residue_trans w hh au (residue_symm bu)
    rcases rc_distance w ha.1 hb.1 with ⟨v,hv,av|bv⟩
    · exact ⟨b,a,v,hb,ha,hv,av,residue_gap_dvd w hh hv av eq,ab⟩
    exact ⟨a,b,v,ha,hb,hv,bv,residue_gap_dvd w hh hv bv (residue_symm eq),
      fun ba => ab (am_rev ba)⟩
  have hm := count_mul w hh hc.1 hcM
  have div : CountDvd Q e o h m := ⟨c,hc.1,hcM⟩
  have me : ¬ SameRow Q m e := by
    intro eq
    obtain ⟨v,hv,hv'⟩ := cd_move w div am_refl eq
    exact ne (factor_one w hh hv hv').1
  obtain ⟨z,hz,xz⟩ := op_fork_prime_reflect w hm me hx
  have nz : ¬ SameRow Q z o := fun zo => read_no_back w hx.2.1
    ⟨z,hz.1,(rc_add_zero w zo).mpr (am_rev ((rc_add_zero w zo).mp xz))⟩
  obtain ⟨a,b,xx,ae,mb⟩ := hx.2.2
  have miss : ¬ CountDvd Q e o h x := fun hit =>
    ne (op_near_unit w hx.1 xx ae hh hit (cd_trans w div mb))
  refine ⟨x,y,z,g,hx,hy,hz,nz,an_swap w xz,hg,fun go' => diff ((rc_add_zero w go').mp yg),
    yg,hgap,diff,?_,?_⟩
  · intro zx
    exact miss (op_span_half w two hh hx.1 oh div ((ag_rows w am_refl zx am_refl).mp xz))
  intro zy
  obtain ⟨s,mg⟩ := (an_group w).reversible.toProbeSum.total m g
  have xy := (ag_rows w am_refl zy am_refl).mp xz
  exact miss (op_span_half w two hh hx.1 oh (cd_add w div hgap mg) (az_rotate w xy yg mg))

#print axioms op_trio_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
