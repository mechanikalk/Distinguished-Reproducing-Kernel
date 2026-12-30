import BRmReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b c d p u y : X}

/-- Fix any clearing d·y = u. For all primes outside one finite
    exception, every count c representing y satisfies p ≤ 2·d·c.
    Otherwise both u and d·c fit inside the signed comparison range. -/
theorem bor_proportion (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hu : Whole Q e o u) (dy : am_mul Q e o d y u) (ny : ¬ Whole Q e o y) :
    BVOutside Q e o (fun p => ∀ c v t, rc_count Q e o c → BVAt Q e o p y c →
      am_mul Q e o d c v → IntrinsicSum Q v v t → Within Q e o p t) := by
  refine bv_map (bgd_range w hu) ?_
  intro p hp range c v t hc yc dc vv
  have hv := count_mul w hd hc dc
  have uv := bv_mul w hp (.inl hd) (.inl hc) (bv_equal w hp am_refl) yc dy dc
  refine (bds_bound w (.inl hp.1) (count_add w hv hv vv)).resolve_left ?_
  intro tp
  have eq := bgd_equal w hp range ⟨v,t,hv,be_self w hv,vv,tp⟩ uv
  exact ny (.inl (count_move w hc ((am_cancel w nd dc dy).mpr (am_rev eq))))

/-- With the rational ordinate fixed before the bound, the same
    exception works for all its representatives on each later grid. -/
theorem bor_range (w : rw_marked Q e o f M D P)
    (hy : ZRational Q e o y) (ny : ¬ Whole Q e o y) (hb : rc_count Q e o b) :
    BVOutside Q e o (fun p => ∀ c, rc_count Q e o c → BVAt Q e o p y c →
      Within Q e o b c) := by
  obtain ⟨d,u,hd,nd,hu,dy⟩ := hy
  obtain ⟨r,hr,db⟩ := cd_mul w hd hb
  obtain ⟨s,rr⟩ := (an_group w).reversible.toProbeSum.total r r
  obtain ⟨m,hm,nm,all⟩ := count_common_multiple w (count_add w hr hr rr)
  refine bv_map (bv_join w (bor_proportion w hd nd hu dy ny) (bv_keep hm nm)) ?_
  rintro p hp ⟨bound,miss⟩ c hc yc
  obtain ⟨k,hk,bc|cb⟩ := rc_distance w hb hc
  · exact ⟨k,hk,bc⟩
  obtain ⟨v,_,dc⟩ := cd_mul w hd hc
  obtain ⟨t,vv⟩ := (an_group w).reversible.toProbeSum.total v v
  have vr := be_mono w hd ⟨k,hk,cb⟩ dc db
  have ps := within_trans w (bound c v t hc yc dc vv) (bds_harmonic_add w vr vr vv rr)
  exact (miss (all p hp.1 hp.2.1 ps)).elim

#print axioms bor_proportion
#print axioms bor_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
