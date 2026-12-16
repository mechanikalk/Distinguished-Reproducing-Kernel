import SignedAntilinear

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

theorem hp_dot_add (w : rw_marked Q e o f M D P)
    (h : hp_dot Q e o A B r) (g : hp_dot Q e o A C s)
    (bc : hp_add Q B C F) (rs : IntrinsicSum Q r s t) : hp_dot Q e o A F t := by
  obtain ⟨i,j,k,l,ai,bj,ck,jk,il⟩ := h
  obtain ⟨p,q,u,v,ap,bq,cu,qu,pv⟩ := g
  obtain ⟨a,ha,_⟩ := am_total w (ad_axis w ai) F.1
  obtain ⟨b,hb,_⟩ := am_total w (ad_axis w bj) F.2.1
  obtain ⟨c,hc,_⟩ := am_total w (ad_axis w ck) F.2.2
  obtain ⟨d,ld⟩ := (an_group w).reversible.toProbeSum.total l v
  exact ⟨a,b,c,d,ha,hb,hc,
    raq_medial w jk qu (ag_distrib w bc.2.1 bj bq hb) (ag_distrib w bc.2.2 ck cu hc) ld,
    raq_medial w il pv (ag_distrib w bc.1 ai ap ha) ld rs⟩

theorem hp_dot_annul (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (ab : hp_wedge Q e o A B C) : hp_dot Q e o A C o := by
  obtain ⟨_,i,j,k,t,ai,bj,ck,jk,_⟩ := hp_dot_total w ha C
  exact ⟨i,j,k,t,ai,bj,ck,jk,hp_first_dot w ab ai bj ck jk⟩

/-- Polarize the repeated column identity at A + F. This works even if
    the signed form has nonzero null vectors. -/
theorem hp_exchange (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B) (hf : hp_axes Q e F)
    (ab : hp_wedge Q e o A B C) (fb : hp_wedge Q e o F B G)
    (ag : hp_dot Q e o A G s) (fc : hp_dot Q e o F C r) : IntrinsicSum Q r s o := by
  obtain ⟨U,af⟩ := hp_add_total w A F
  obtain ⟨V,cg⟩ := hp_add_total w C G
  have hu : hp_axes Q e U := ⟨an_sum_axis w ha.1 hf.1 af.1,
    an_sum_axis w ha.2.1 hf.2.1 af.2.1,an_sum_axis w ha.2.2 hf.2.2 af.2.2⟩
  have ub : hp_wedge Q e o U B V :=
    ⟨hp_minor_left w ab.1 fb.1 af.2.1 af.2.2 cg.1,
     hp_minor_left w ab.2.1 fb.2.1 af.2.2 af.1 cg.2.1,
     hp_minor_left w ab.2.2 fb.2.2 af.1 af.2.1 cg.2.2⟩
  have hv := hp_wedge_axes w hb ub
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  obtain ⟨t,sr⟩ := g.reversible.toProbeSum.total s r
  have av := hp_dot_add w (hp_dot_annul w ha ab) ag cg (zero s).1
  have fv := hp_dot_add w fc (hp_dot_annul w hf fb) cg (zero r).2
  have vu := hp_dot_add w (hp_dot_swap w hv av) (hp_dot_swap w hv fv) af sr
  obtain ⟨_,_,_,_,ai,bj,ck,jk,it⟩ := hp_dot_swap w hu vu
  have eq := g.single it (hp_first_dot w ub ai bj ck jk)
  exact an_swap w ((ag_rows w am_refl am_refl eq).mp sr)

theorem hp_exchange_zero (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B) (hf : hp_axes Q e F)
    (ab : hp_wedge Q e o A B C) (fb : hp_wedge Q e o F B G)
    (ag : hp_dot Q e o A G o) (fc : hp_dot Q e o F C r) : SameRow Q r o := by
  have g := an_group w
  exact g.single (g.reversible.toProbeSum.zero g.origin r).2 (hp_exchange w ha hb hf ab fb ag fc)

/-- The complement of the two polar inputs has zero wedge with the pole.
    Only three tests of the alternating volume are needed. -/
theorem hp_perpendicular_wedge (w : rw_marked Q e o f M D P)
    (ab : hp_polar Q e o f sign A x B y T p) (uz : hp_coords Q e o f U z)
    (ua : hs_pair Q e o sign U.1 z A.1 x o) (ub : hs_pair Q e o sign U.1 z B.1 y o)
    (tu : hp_wedge Q e o T U C) : hp_same Q C (o,o,o) := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  have test {F : X × X × X} {r : X} (hf : hp_axes Q e F)
      (fc : hp_dot Q e o F C r) : SameRow Q r o := by
    obtain ⟨v,fv⟩ := hp_coords_total w hf
    obtain ⟨Z,s,fu⟩ := hp_polar_total w sign fv uz
    obtain ⟨i,fa⟩ := hs_total w sign hf.1 ab.1.1.1 v x
    obtain ⟨j,fb⟩ := hs_total w sign hf.1 ab.2.1.1.1 v y
    have det : hp_minor Q e o i j o o o :=
      ⟨o,o,am_zero_right w (hs_axis w fa),am_zero_right w (hs_axis w fb),(zero o).1⟩
    have hit := (hp_lagrange_minor w fu ab fa fb ua ub).mp det
    obtain ⟨G,fg,gz⟩ := fu.2.2.2
    exact hp_exchange_zero w ab.2.2.1.1 uz.1 hf tu fg
      (hp_read_dot w ab.2.2.1 fu.2.2.1 gz hit) fc
  have h₀ : hp_axes Q e (e,o,o) := ⟨am_unit,am_null w,am_null w⟩
  have h₁ : hp_axes Q e (o,e,o) := ⟨am_null w,am_unit,am_null w⟩
  have h₂ : hp_axes Q e (o,o,e) := ⟨am_null w,am_null w,am_unit⟩
  exact ⟨test h₀ (r := C.1)
      ⟨C.1,o,o,o,am_one_left,am_zero_left,am_zero_left,(zero o).1,(zero C.1).2⟩,
    test h₁ (r := C.2.1)
      ⟨o,C.2.1,o,C.2.1,am_zero_left,am_one_left,am_zero_left,(zero C.2.1).2,(zero C.2.1).1⟩,
    test h₂ (r := C.2.2)
      ⟨o,o,C.2.2,C.2.2,am_zero_left,am_zero_left,am_one_left,(zero C.2.2).1,(zero C.2.2).1⟩⟩

/-- If the pole is live, every vector in the common perpendicular is its
    scalar multiple, including a vector with zero signed norm. -/
theorem hp_complement (w : rw_marked Q e o f M D P)
    (ab : hp_polar Q e o f sign A x B y T p) (live : ¬ hp_same Q T (o,o,o))
    (uz : hp_coords Q e o f U z)
    (ua : hs_pair Q e o sign U.1 z A.1 x o) (ub : hs_pair Q e o sign U.1 z B.1 y o) :
    ∃ k, am_mul Q e o k T.1 U.1 ∧ am_mul Q e o k p z := by
  have tp := ab.2.2.1
  obtain ⟨C,tu⟩ := hp_total w tp.1 U
  have van := hp_perpendicular_wedge w ab uz ua ub tu
  obtain ⟨k,mul⟩ := ((hp_dependence w tp.1 uz.1 tu).mp van).resolve_left live
  obtain ⟨v,kv,_⟩ := am_total w (ad_axis w mul.1) p
  have uv := hp_coords_scale w (Z := U) tp mul kv
  obtain ⟨_,vf,sv⟩ := uv.2
  obtain ⟨_,zf,sz⟩ := uz.2
  have vz := (an_group w).single
    ((ag_rows w am_refl (am_congr w vf zf am_refl am_refl) am_refl).mp sv) sz
  exact ⟨k,mul.1,am_move w kv am_refl am_refl vz⟩

theorem hp_live_pole (w : rw_marked Q e o f M D P)
    (ab : hp_polar Q e o f sign A x B y T p)
    (na : ¬ hs_pair Q e o sign A.1 x A.1 x o) (nb : ¬ hs_pair Q e o sign B.1 y B.1 y o)
    (orth : hs_pair Q e o sign A.1 x B.1 y o) : ¬ hp_same Q T (o,o,o) := by
  obtain ⟨i,aa⟩ := hs_total w sign ab.1.1.1 ab.1.1.1 x x
  obtain ⟨j,bb⟩ := hs_total w sign ab.2.1.1.1 ab.2.1.1.1 y y
  obtain ⟨k,ij,_⟩ := am_total w (hs_axis w aa) j
  have nk := aq_live w ij (fun h => na ((hs_zero w aa).mp h)) (fun h => nb ((hs_zero w bb).mp h))
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have tt := (hp_lagrange_minor w ab ab aa orth (hs_swap w orth am_star_zero) bb).mp
    (show hp_minor Q e o i o o j k from ⟨k,o,ij,am_zero_left,(zero k).1⟩)
  intro h
  obtain ⟨ao,xo⟩ := (hs_anisotropic w).mp ((hp_compact_null w ab.2.2.1).mpr h)
  have z : hs_sign Q o sign o o := by
    cases sign with
    | true => exact am_refl
    | false => exact (zero o).1
  exact nk ((hs_zero w tt).mpr ⟨o,o,o,o,.inl ⟨ao,am_refl⟩,.inl ⟨ao,am_refl⟩,
    ap_compat w (ap_zero w p) (am_rev xo) am_refl am_refl,z,(zero o).1⟩)

#print axioms hp_dot_add
#print axioms hp_dot_annul
#print axioms hp_exchange
#print axioms hp_exchange_zero
#print axioms hp_perpendicular_wedge
#print axioms hp_complement
#print axioms hp_live_pole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
