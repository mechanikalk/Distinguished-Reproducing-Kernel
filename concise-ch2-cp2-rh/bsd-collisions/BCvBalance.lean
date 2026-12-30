import BOpReturn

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

/-- The selected pairs cost at most the selected entries and a
    contribution from the collisions at the same label. -/
def BCvSide (Q : X → X → Prop) (e o u v b c d : X) : Prop :=
  ∃ x y z r, am_mul Q e o v c x ∧ am_mul Q e o v b y ∧ am_mul Q e o u d z ∧
    IntrinsicSum Q y z r ∧ Within Q e o x r

/-- Retain both comparisons. The complementary entries complete u k,
    and their pairs complete u a, with the very same collision count. -/
def BCvBalance (Q : X → X → Prop) (e o u v a b c d k : X) : Prop :=
  BCvSide Q e o u v b c d ∧
  ∃ b' c' i j, IntrinsicSum Q b b' i ∧ IntrinsicSum Q c c' j ∧
    am_mul Q e o u k i ∧ am_mul Q e o u a j ∧ BCvSide Q e o u v b' c' d

theorem bcv_balance_zero (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) :
    ∀ a b c d k, SameRow Q a o → SameRow Q b o → SameRow Q c o → SameRow Q d o →
      SameRow Q k o → BCvBalance Q e o u v a b c d k := by
  intro a b c d k ao bo co do' ko
  have uz := am_zero_right w (cd_axis w hu)
  have vz := am_zero_right w (cd_axis w hv)
  have ud := am_move w uz am_refl (am_rev do') am_refl
  have oo : IntrinsicSum Q o o o := (rc_add_zero w am_refl).mpr am_refl
  exact ⟨⟨o,o,o,o,am_move w vz am_refl (am_rev co) am_refl,
      am_move w vz am_refl (am_rev bo) am_refl,ud,oo,bo_inside w⟩,
    o,o,o,o,(rc_add_zero w am_refl).mpr bo,(rc_add_zero w am_refl).mpr co,
    am_move w uz am_refl (am_rev ko) am_refl,am_move w uz am_refl (am_rev ao) am_refl,
    o,o,o,o,vz,vz,ud,oo,bo_inside w⟩

theorem bcv_side_add (w : rw_marked Q e o f M D P) {B E F : X}
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (left : BCvSide Q e o u v b c d) (right : BCvSide Q e o u v y z t)
    (by' : IntrinsicSum Q b y B) (cz : IntrinsicSum Q c z E) (dt : IntrinsicSum Q d t F) :
    BCvSide Q e o u v B E F := by
  obtain ⟨x₁,y₁,z₁,r₁,vc,vb,ud,yz,first⟩ := left
  obtain ⟨x₂,y₂,z₂,r₂,vz,vy,ut,yz',second⟩ := right
  obtain ⟨X',vE,_⟩ := am_total w (cd_axis w hv) E
  obtain ⟨Y',vB,_⟩ := am_total w (cd_axis w hv) B
  obtain ⟨Z',uF,_⟩ := am_total w (cd_axis w hu) F
  obtain ⟨r,rr⟩ := (an_group w).reversible.toProbeSum.total r₁ r₂
  exact ⟨X',Y',Z',r,vE,vB,uF,bp_grid w yz yz' rr
    (ag_distrib w by' vb vy vB) (ag_distrib w dt ud ut uF),
    bds_harmonic_add w first second (ag_distrib w cz vc vz vE) rr⟩

theorem bcv_balance_add (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) :
    ∀ a b c d i x y z t j A B E F k, BCvBalance Q e o u v a b c d i →
      BCvBalance Q e o u v x y z t j →
      IntrinsicSum Q a x A → IntrinsicSum Q b y B → IntrinsicSum Q c z E →
      IntrinsicSum Q d t F → IntrinsicSum Q i j k → BCvBalance Q e o u v A B E F k := by
  rintro a b c d i x y z t j A B E F k ⟨left,b',c',g,h,bb,cc,ui,ua,other⟩
    ⟨right,y',z',l,r,yy,zz,uj,ux,rest⟩ ax by' cz dt ij
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨B',by''⟩ := plus b' y'
  obtain ⟨E',cz'⟩ := plus c' z'
  obtain ⟨s,uk,_⟩ := am_total w (cd_axis w hu) k
  obtain ⟨q,uA,_⟩ := am_total w (cd_axis w hu) A
  exact ⟨bcv_side_add w hu hv left right by' cz dt,B',E',s,q,
    bp_grid w bb yy (ag_distrib w ij ui uj uk) by' by'',
    bp_grid w cc zz (ag_distrib w ax ua ux uA) cz cz',uk,uA,
    bcv_side_add w hu hv other rest by'' cz' dt⟩

/-- Multiply the label bound v a ≤ d + v by b and use b d ≤ u d. -/
theorem bcv_side (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hc : rc_count Q e o c) (hd : rc_count Q e o d)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (ab : am_mul Q e o a b c) (bu : Within Q e o b u)
    (va : am_mul Q e o v a x) (dv : IntrinsicSum Q d v y)
    (le : Within Q e o x y) : BCvSide Q e o u v b c d := by
  obtain ⟨s,_,vc⟩ := cd_mul w hv hc
  obtain ⟨t,_,vb⟩ := cd_mul w hv hb
  obtain ⟨z,_,ud⟩ := cd_mul w hu hd
  obtain ⟨r,tz⟩ := (an_group w).reversible.toProbeSum.total t z
  obtain ⟨g,_,bd⟩ := cd_mul w hb hd
  obtain ⟨h,_,by'⟩ := cd_mul w hb (count_add w hd hv dv)
  have bx := packet_commute w va (aq_comm w ab (cd_axis w hb)) vc
  have gz := be_mono w hd bu (aq_comm w bd (cd_axis w hd)) (aq_comm w ud (cd_axis w hd))
  have gt := ag_distrib w dv bd (aq_comm w vb (cd_axis w hb)) by'
  exact ⟨s,t,z,r,vc,vb,ud,tz,within_trans w (be_mono w hb le bx by')
    (bds_harmonic_add w gz (bo_inside w) gt (an_swap w tz))⟩

/-- Apply the same label bound to the selected and complementary
    counts. Distributivity fixes the complementary pair count. -/
theorem bcv_balance (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (hc : rc_count Q e o c)
    (hd : rc_count Q e o d) (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (ab : am_mul Q e o a b c) (bu : Within Q e o b u)
    (va : am_mul Q e o v a x) (dv : IntrinsicSum Q d v y)
    (le : Within Q e o x y) : BCvBalance Q e o u v a b c d e := by
  have first := bcv_side w hb hc hd hu hv ab bu va dv le
  obtain ⟨b',hb',bb⟩ := bu
  obtain ⟨c',hc',ab'⟩ := cd_mul w ha hb'
  obtain ⟨j,_,au⟩ := cd_mul w ha hu
  exact ⟨first,b',c',u,j,bb,ag_distrib w bb ab ab' au,am_one_right w (cd_axis w hu),
    aq_comm w au (cd_axis w hu),
    bcv_side w hb' hc' hd hu hv ab' ⟨b,hb,an_swap w bb⟩ va dv le⟩

#print axioms BCvSide
#print axioms BCvBalance
#print axioms bcv_balance_zero
#print axioms bcv_side_add
#print axioms bcv_balance_add
#print axioms bcv_side
#print axioms bcv_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
