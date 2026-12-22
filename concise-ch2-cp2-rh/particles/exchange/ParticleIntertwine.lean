import ParticleInterior
import ParticleExchange

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Reverse an observed increment by reversing its weighted row. -/
theorem particle_gap_return (w : rw_marked Q e o f M D₀ P)
    (ax : IntrinsicSum Q a x b) (ux : am_mul Q e o u x z) (yz : IntrinsicSum Q y z o) :
    ExchangeGap Q e o u a b y := by
  have law := an_group w
  obtain ⟨i,xi,_⟩ := law.inverse x
  obtain ⟨_,ui,_⟩ := am_total w (ad_axis w ux) i
  have eq := an_unique w (ag_distrib w xi ux ui (am_zero_right w (ad_axis w ux))) (an_swap w yz)
  exact ⟨i,particle_regroup w ax xi (law.reversible.toProbeSum.zero (ra_origin w) a).2,
    am_move w ui am_refl am_refl eq⟩

theorem particle_two_gaps (w : rw_marked Q e o f M D₀ P)
    (ax : IntrinsicSum Q a x b) (by' : IntrinsicSum Q b y c)
    (dx : am_mul Q e o d x i) (uy : am_mul Q e o u y j) (zj : IntrinsicSum Q z j i) :
    ∃ m n, ExchangeGap Q e o d b a m ∧ ExchangeGap Q e o u b c n ∧ IntrinsicSum Q m n z := by
  have law := an_group w
  obtain ⟨n,jn,_⟩ := law.inverse j
  exact ⟨i,n,⟨x,ax,dx⟩,particle_gap_return w by' uy (an_swap w jn),
    particle_regroup w zj jn (law.reversible.toProbeSum.zero (ra_origin w) z).2⟩

/-- Compare arbitrary inputs and outputs on both coordinate systems.
    The only multipliers here are the counts of the six rectangles.
    No eigenvalue or nonvanishing condition on the input is used. -/
theorem particle_intertwine (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U)
    (input : DegreeCoordinates Q e o h p a b c d I J N W)
    (action : FluxAction Q e o e g r t k a b c d A E F G)
    (output : DegreeCoordinates Q e o h p A E F G X₁ X₂ A₁ A₂) :
    ExchangeAction Q e o U t U k k t I J N W X₁ X₂ A₁ A₂ := by
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  obtain ⟨l,five⟩ := add k e
  obtain ⟨x,y,u,v,n,ix,ju,nv,xy,yd,un,tx,ty⟩ :=
    particle_increments w two three third twice input
  obtain ⟨R,rc,_⟩ := am_total w (ad_axis w rt) c
  obtain ⟨S,td,_⟩ := am_total w (ad_axis w tx) d
  obtain ⟨B,rb,_⟩ := am_total w (ad_axis w rt) b
  obtain ⟨i,j,zero,ri,sj,ti,kj,ls⟩ :=
    particle_flux_differences w two three four five neg rc td rb action
  obtain ⟨ax,_,_,_,_,_,he,pe,hf,au,av,gh,ae,_,pf,qg⟩ := output
  have hi := particle_reassociate w (am_reverse w third) ti am_one_left
  have eq := am_congr w he hi am_refl am_refl
  have ai := (ag_rows w am_refl eq am_refl).mp au
  obtain ⟨_,ri',_⟩ := am_total w (ad_axis w rt) i
  have ii := (ag_rows w eq eq am_refl).mp (ad_right w group twice he he pe)
  have ri'' := am_move w ri' am_refl am_refl
    (group.single (ad_right w group two am_one_left am_one_left ri') ii)
  obtain ⟨m,bc⟩ := add b c
  have tu := particle_merge w xy tx ty bc
  obtain ⟨_,rm,_⟩ := am_total w (ad_axis w rt) m
  obtain ⟨_,kn,_⟩ := am_total w (ad_axis w kj) n
  obtain ⟨_,ku,_⟩ := am_total w (ad_axis w kj) u
  obtain ⟨_,kv,_⟩ := am_total w (ad_axis w kj) v
  have yn := particle_second_inner w two three four third rb rc td zero ri sj kj hf ri'' av gh ty yd kn
  have zw := az_rotate w yn (an_swap w (ag_distrib w un ku kn kv))
    (group.reversible.toProbeSum.zero (ra_origin w) _).1
  exact ⟨particle_gap_return w ix (am_compose w rt tx rb) ((ag_rows w ax am_refl am_refl).mp zero),
    particle_two_gaps w ix ju tx (am_compose w rt tu rm) (particle_first_inner w two rb rc zero ri ai bc rm),
    particle_two_gaps w ju nv ku kv zw, v,nv,
    particle_last_report w two three four five rb rc td zero ri sj ti kj ls ae pf qg tu bc ty yd un⟩

#print axioms particle_gap_return
#print axioms particle_two_gaps
#print axioms particle_intertwine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
