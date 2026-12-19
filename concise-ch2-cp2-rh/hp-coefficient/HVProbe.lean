import HVStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i d z q u h v g c p n r : X}
variable {K L : X → X → X → Prop}

/-- Preserve the original four entries in the identity basis. Each
    probe step supplies both updates with the very same prime norm. -/
theorem hv_walk (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) :
    ProbeWalk Q e o K L i d q u h v g ↔
      ∃ U H V G, HVWalk Q e o i z q u h v g U H V G := by
  constructor
  · intro walk
    have rz := am_closed w dd (ad_axis w dd)
    have plus := (an_group w).reversible.toProbeSum.total
    suffices Aligned Q e u ∧ Aligned Q e h ∧ Aligned Q e v ∧ Aligned Q e g ∧
        ∃ U H V G, HVWalk Q e o i z q u h v g U H V G from this.2.2.2.2
    refine walk (fun q u h v g => Aligned Q e u ∧ Aligned Q e h ∧
      Aligned Q e v ∧ Aligned Q e g ∧ ∃ U H V G, HVWalk Q e o i z q u h v g U H V G)
      ⟨am_unit,am_null w,am_null w,am_unit,o,o,o,o,fun _ start _ => start⟩ ?_
    rintro q u h v g m p b x j y k ⟨ru,rh,rv,rg,U,H,V,G,old⟩ hp pq fr xp jo yp ko
    obtain ⟨n,pn,_⟩ := gaussian_norm w hi hp.1
    have rn := (norm_pair_axis w pn).1
    have one := (probe_step_iff w k' l' fr fr dd pn ru rh).mp ⟨xp,jo⟩
    have two := (probe_step_iff w k' l' fr fr dd pn rv rg).mp ⟨yp,ko⟩
    obtain ⟨rx,rj⟩ := norm_step_axes w ru rh one
    obtain ⟨ry,rk⟩ := norm_step_axes w rv rg two
    obtain ⟨a,hu⟩ := plus H u
    obtain ⟨c,gv⟩ := plus G v
    obtain ⟨X₁,J,left⟩ := norm_step_total w rz rn U a
    obtain ⟨Y,T,right⟩ := norm_step_total w rz rn V c
    exact ⟨rx,rj,ry,rk,X₁,J,Y,T,fun R start step =>
      step q u h v g U H V G p m n x j y k X₁ J Y T (old R start step)
        hp pq pn ⟨one,a,hu,left⟩ ⟨two,c,gv,right⟩⟩
  rintro ⟨U,H,V,G,walk⟩
  obtain ⟨b,fr,_⟩ := frame_complete w (ap_scalar w am_unit) (am_one_live w)
  refine walk (fun q u h v g _ _ _ _ => ProbeWalk Q e o K L i d q u h v g)
    (fun _ start _ => start) ?_
  intro a u h v g U H V G p m n x j y k X₁ J Y T old hp pa pn one two
  obtain ⟨ru,rh,rv,rg⟩ := hj_axes w k' l' hi dd old
  exact probe_walk_step old hp pa fr
    ((probe_step_iff w k' l' fr fr dd pn ru rh).mpr one.1)
    ((probe_step_iff w k' l' fr fr dd pn rv rg).mpr two.1)

/-- Forgetting the linear coefficient gives exactly the original trace. -/
theorem hv_trace (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) :
    ProbeTrace Q e o K L i d q c ↔ ∃ t, HVCoefficient Q e o i z q c t := by
  constructor
  · rintro ⟨u,h,v,g,walk,ug⟩
    obtain ⟨U,H,V,G,full⟩ := (hv_walk w hi k' l' dd).mp walk
    obtain ⟨t,add⟩ := (an_group w).reversible.toProbeSum.total U G
    exact ⟨t,u,h,v,g,U,H,V,G,full,ug,add⟩
  rintro ⟨_,u,h,v,g,U,H,V,G,full,ug,_⟩
  exact ⟨u,h,v,g,(hv_walk w hi k' l' dd).mpr ⟨U,H,V,G,full⟩,ug⟩

/-- At the one-prime zero the identity columns have linear coefficient one. -/
theorem hv_one (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (en : IntrinsicSum Q e n r) (rz : Aligned Q e z) (dd : IntrinsicSum Q r z o) :
    HVCoefficient Q e o i z p o e := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨a,ea,_⟩ := hi
  have rn := (norm_pair_axis w pn).1
  have nz := an_swap w (az_difference w dd ea en)
  have left : HVStep Q e o z n e o o o a z e e :=
    ⟨⟨z,n,am_one_right w rz,(zero z).1,am_one_right w rn,nz⟩,
      e,(zero e).1,second_start w rz rn⟩
  have right : HVStep Q e o z n o e o o e e o o :=
    ⟨second_start w rz rn,o,(zero o).1,
      o,o,am_zero_right w rz,(zero o).1,am_zero_right w rn,(zero o).1⟩
  exact ⟨a,z,e,e,e,e,o,o,fun _ start step =>
    step e e o o e o o o o p p n a z e e e e o o start hp
      (am_one_right w (gaussian_axis w hp.1)) pn left right,
    an_swap w ea,(zero e).2⟩

#print axioms hv_walk
#print axioms hv_trace
#print axioms hv_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
