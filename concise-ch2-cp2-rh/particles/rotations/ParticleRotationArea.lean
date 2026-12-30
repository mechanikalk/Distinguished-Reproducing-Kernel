import ParticleMixingReturn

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
variable {e o f r t D x y u v : X}
variable {H' I' J' A' B' C' T' : X → X → Prop}

/-- Pulling a quadratic back through a motion and then moving its area
    output forward introduces exactly one determinant factor. -/
theorem particle_rotation_transport (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kt : TableAction K T') (rd : Aligned Q e D)
    (det : ∀ x y u v a b, T' x u → T' y v → wa Q e f o x y a →
      am_mul Q e o D a b → wa Q e f o u v b)
    (ah : SectionMove T' A' H') (xu : T' x u) (yv : T' y v)
    (xy : AreaOutput Q e o f A' x y) :
    AreaOutput Q e o f (SectionScale Q e o D H') u v := by
  intro l
  obtain ⟨s,sl⟩ := kt.onto l
  obtain ⟨z,i,j,k,d,p,xs,xi,sj,zk,ys,id,pj⟩ := xy s
  obtain ⟨q,zq⟩ := kt.total z
  obtain ⟨a,di,_⟩ := am_total w rd i
  obtain ⟨b,dj,_⟩ := am_total w rd j
  obtain ⟨c,dk,_⟩ := am_total w rd k
  obtain ⟨h,dd,_⟩ := am_total w rd d
  obtain ⟨m,dp,_⟩ := am_total w rd p
  exact ⟨q,a,b,c,h,m,(hs_action_linear w kc lp kt).2.2.1 xu sl zq xs,
    ⟨i,(ah xu i).mp xi,di⟩,⟨j,(ah sl j).mp sj,dj⟩,⟨k,(ah zq k).mp zk,dk⟩,
    det y s v l d h yv sl ys dd,ag_distrib w id di dd dp,ag_distrib w pj dp dj dk⟩

/-- The composition sees two determinant factors while the third
    graph sees one. A preimage of the unit makes cancellation exact. -/
theorem particle_rotation_det (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kt : TableAction K T')
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ah : SectionMove T' A' H') (bi : SectionMove T' B' I') (cj : SectionMove T' C' J')
    (kh : TableAction K (AreaOutput Q e o f H')) (ki : TableAction K (AreaOutput Q e o f I'))
    (rule : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
      AreaOutput Q e o f J' x p)
    (pulled : ∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
      AreaOutput Q e o f C' x p) :
    ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a := by
  obtain ⟨d,_,⟨b,_,db⟩,_,det⟩ := particle_alternating_area w kc lp kt
  have rd := ad_axis w db
  have nd : ¬ SameRow Q d o := fun h => am_one_live w ((am_zero w db).mpr (.inl h))
  obtain ⟨n,ne⟩ := kh.onto e
  obtain ⟨u,un⟩ := ki.onto n
  obtain ⟨x,xu⟩ := kt.onto u
  obtain ⟨y,xy,_⟩ := particle_area_total w kc two three pb x
  obtain ⟨z,yz,_⟩ := particle_area_total w kc two three pa y
  obtain ⟨v,yv⟩ := kt.total y
  obtain ⟨p,zp⟩ := kt.total z
  have uv := particle_rotation_transport w kc lp kt rd det bi xu yv xy
  have vp := particle_rotation_transport w kc lp kt rd det ah yv zp yz
  have up := particle_rotation_transport w kc lp kt rd det cj xu zp (pulled x y z xy yz)
  obtain ⟨l,dl,dp⟩ := particle_closure_twice w kc lp two three ph pi rd un ne uv vp
  have ps := (particle_power_space w kc lp r).2.1.1 d J' rd pj
  have eq := particle_area_unique w kc two three ps
    (particle_closure_scale w (rule u n e un ne) dl) up
  have de := am_trans (am_congr w (am_one_right w rd) dl am_refl am_refl)
    ((am_cancel w nd dp dl).mpr (am_rev eq))
  intro a b c h i ac bh ab
  exact det a b c h i i ac bh ab (am_move w am_one_left (am_rev de) am_refl am_refl)

/-- The three pullbacks may be arbitrary quadratic graphs. Their
    ordered product survives exactly for motions preserving signed
    area. These motions also transport all three actions on both faces. -/
theorem particle_rotation_area (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kt : TableAction K T')
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B') (pc : PowerSpace Q e o K r C')
    (ah : SectionMove T' A' H') (bi : SectionMove T' B' I') (cj : SectionMove T' C' J')
    (kh : TableAction K (AreaOutput Q e o f H')) (ki : TableAction K (AreaOutput Q e o f I'))
    (kj : TableAction K (AreaOutput Q e o f J'))
    (rule : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
      AreaOutput Q e o f J' x p) :
    let area := ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a
    let acts := fun (F' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f F') ∧ TableAction L (AreaOutput Q e o f F')
    ((∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
      AreaOutput Q e o f C' x p) ↔ area) ∧ (area → acts A' ∧ acts B' ∧ acts C') := by
  intro area acts
  refine ⟨⟨particle_rotation_det w kc lp two three kt ph pi pj pa pb ah bi cj kh ki rule,
    fun keep => particle_rephase_carry w kc lp kt keep ah bi cj rule⟩,?_⟩
  intro keep
  have rev := hs_action_reverse kt
  have inv : ∀ x y, T' x y ↔ Reverse T' y x := fun _ _ => Iff.rfl
  exact ⟨particle_turns_cycle w kc lp two three kt rev inv keep pa ah kh,
    particle_turns_cycle w kc lp two three kt rev inv keep pb bi ki,
    particle_turns_cycle w kc lp two three kt rev inv keep pc cj kj⟩

#print axioms particle_rotation_transport
#print axioms particle_rotation_det
#print axioms particle_rotation_area
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
