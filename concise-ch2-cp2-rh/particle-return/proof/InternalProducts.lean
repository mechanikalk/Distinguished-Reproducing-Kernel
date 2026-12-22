import InternalCriticalMotions

set_option autoImplicit false
set_option genInjectivity false

-- ParticleThirdBalance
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
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Compare averaging with the unit difference and the sum over a
    singleton and a repeated reading. The two tests give the same rows. -/
theorem particle_third_balance (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) :
    ∃ d p n, am_mul Q e o t d e ∧ am_mul Q e o t p r ∧ am_mul Q e o t n g ∧
    IntrinsicSum Q d p e ∧ IntrinsicSum Q d n o ∧ ¬ SameRow Q p n ∧
    IntrinsicSum Q e n p ∧ (∃ c, IntrinsicSum Q n n c ∧ IntrinsicSum Q p c o) ∧
    ∀ a b, (IntrinsicSum Q e b a ∧ ∃ c, IntrinsicSum Q b b c ∧ IntrinsicSum Q a c o) ↔
      SameRow Q a p ∧ SameRow Q b n := by
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have cr := rc_succ (count_one w) two
  have nt := roc_live w cr three
  have rt := am_star_axis w (rc_self w (rc_succ cr three))
  obtain ⟨d,_,_,_,td,_⟩ := am_inverse w rt nt
  obtain ⟨p,dd⟩ := law.reversible.toProbeSum.total d d
  have rd := (ri_double w two).mpr dd
  have tp := raq_cross w rd td (am_one_right w (ad_axis w rd))
  have dp := ad_right w law (an_swap w three) am_one_left rd td
  obtain ⟨n,dn⟩ := law.reversible.onto d o
  obtain ⟨v,tv,_⟩ := am_total w rt n
  have tn := am_move w tv am_refl am_refl
    (an_unique w (ag_distrib w dn td tv (am_zero_right w rt)) neg)
  have gap := an_swap w (az_rotate w (an_swap w dn) dp (zero p).1)
  have diff : ¬ SameRow Q p n :=
    fun eq => am_one_live w (law.cancel (an_swap w gap) (zero n).2 eq)
  have pn := an_swap w (az_rotate w (an_swap w dn) dd (zero d).1)
  obtain ⟨k,nn⟩ := law.reversible.toProbeSum.total n n
  have sum := az_rotate w pn nn dn
  refine ⟨d,p,n,td,tp,tn,dp,dn,diff,gap,⟨k,nn,sum⟩,?_⟩
  intro a b
  constructor
  · rintro ⟨ab,c,bb,ac⟩
    obtain ⟨u,tu,_⟩ := am_total w rt b
    have bc := ad_right w law (an_swap w three) am_one_left ((ri_double w two).mpr bb) tu
    have bn := (am_cancel w nt tu tn).mpr (an_unique w (az_rotate w ab bc ac) neg)
    exact ⟨law.single ((ag_rows w am_refl bn am_refl).mp ab) gap,bn⟩
  rintro ⟨ap,bn⟩
  exact ⟨(ag_rows w am_refl bn ap).mpr gap,k,(ag_rows w bn bn am_refl).mpr nn,
    (ag_rows w ap am_refl am_refl).mpr sum⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleThirdCensus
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
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- What multiplier, repeated once per single projection report,
    equals the two-image response of this same section? -/
def CensusGain (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (R' S' F' : X → X → Prop) (q : X) : Prop :=
  ∃ j m c u, JointMode Q e o K R' S' j u F' ∧ ProjectionCensus Q e o j m c ∧ am_mul Q e o m q u


/-- The number of single reports on a live quadratic cannot vary
    with the representatives used in the measurement. -/
theorem particle_third_census (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pf : PowerSpace Q e o K r F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o) :
    CensusGain Q e o K R' S' F' q ↔ ∃ u, am_mul Q e o t q u ∧ TraceGain Q e o R' S' F' u := by
  have cr := rc_succ (count_one w) two
  obtain ⟨v,tt,_⟩ := am_total w (am_star_axis w (rc_self w (rc_succ cr three))) t
  constructor
  · rintro ⟨j,m,c,u,jm,count,mq⟩
    obtain ⟨x,z,fx,nz⟩ := live
    have rj := particle_order_separate w kc two three pf jm.1 fx nz
    have jt := (ag_rows w rj am_refl am_refl).mp three
    have mt := ((thermal_census_shape w (count_move w cr rj) (an_swap w jt) tt).mp count).1
    exact ⟨u,am_move w mq mt am_refl am_refl,jm.2⟩
  rintro ⟨u,tq,resp⟩
  exact ⟨r,t,v,u,⟨pf,resp⟩,(thermal_census_shape w cr (an_swap w three) tt).mpr
    ⟨am_refl,am_refl⟩,tq⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCompositionFrame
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
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- On a live quadratic, the same reading fixes the trace gain and
    the projection count. Cancelling that count determines the gain
    per report up to agreement of rows. -/
theorem particle_composition_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (dk : TableAction K S')
    (jm : JointMode Q e o K R' S' r u F')
    (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o) (tp : am_mul Q e o t p u) :
    ∀ q, CensusGain Q e o K R' S' F' q ↔ SameRow Q q p := by
  intro q
  refine (particle_third_census w kc two three jm.1 live).trans ?_
  constructor
  · rintro ⟨v,tq,gain⟩
    have other : JointMode Q e o K R' S' r v F' := ⟨jm.1,gain⟩
    have vu := (particle_joint_indices w kc two three ck dk other jm live).2
    exact (am_cancel w (roc_live w (rc_succ (count_one w) two) three) tq tp).mpr vu
  intro qp
  exact ⟨u,am_move w tp am_refl (am_rev qp) am_refl,jm.2⟩


/-- Keep the original unit and the two primitive readings through
    every product. The two squares and the mixed product are live at
    the same point and use one pair of motions for all three tests. -/
theorem particle_composition_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (tp : am_mul Q e o t p r) (tn : am_mul Q e o t n g) :
    ∃ x H' F' G' A' B' C' D' U' V' W' R' S',
      let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
      hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
      hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
      SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
      SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
      TableAction K R' ∧ TableAction K S' ∧ (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
      TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧
      TraceGain Q e o R' S' V' e ∧ TraceGain Q e o R' S' W' h ∧
      (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q n) ∧
      (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
      (∀ q, CensusGain Q e o K R' S' C' q ↔ SameRow Q q n) := by
  obtain ⟨x,H',F',G',A',B',C',D',U',V',W',pair,first,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb⟩ := particle_line_ten w kc lp two three
  obtain ⟨R',S',test,dual,_,_,back,_,_,fr,gr,fs,gs,_⟩ :=
    particle_factor_complete w kc lp two three pair hb.1.1 fg ph
  obtain ⟨_,_,_,ta,tb,tc,td,tu,tv,tw,_⟩ := particle_trace_lines w kc two three neg opp ph
    fr gr fs gs all hh.1.1 hf.1.1 hg.1.1 ha.1.1 hb.1.1 hc.1.1 ff fg gg fa fb gc gb
  exact ⟨x,H',F',G',A',B',C',D',U',V',W',R',S',pair,first,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,test.1,dual.1,back,td,tu,tv,tw,
    particle_composition_gain w kc two three test.1 dual.1 ⟨ha.1,ta⟩ ⟨x,e,ha.2.2,am_one_live w⟩ tn,
    particle_composition_gain w kc two three test.1 dual.1 ⟨hb.1,tb⟩ ⟨x,e,hb.2.2,am_one_live w⟩ tp,
    particle_composition_gain w kc two three test.1 dual.1 ⟨hc.1,tc⟩ ⟨x,e,hc.2.2,am_one_live w⟩ tn⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCompositionPositions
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
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- An attained scaling order and one of its thermal projection
    reports. The probe need not specify a section or an axis phase. -/
def Position (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (j i : X) : Prop :=
  SectionOrder Q e o K j ∧ rc_count Q e o i ∧ ShellProjection Q e o j i


/-- Every position is realized by a live section with the reported
    transverse weight. Conversely such a reading supplies the report. -/
theorem particle_composition_positions (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    ∀ j i, Position Q e o K j i ↔
      ∃ F', PowerSpace Q e o K j F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧
        SectionOrder Q e o K i ∧ AxisWeight Q e o K L i F' := by
  intro j i
  constructor
  · intro pos
    obtain ⟨index,F',pf,live,weight⟩ := (particle_line_reports w kc lp two three four pos.1 i).mp pos.2
    exact ⟨F',pf,live,index,weight⟩
  rintro ⟨F',pf,live,index,weight⟩
  have order : SectionOrder Q e o K j := ⟨F',pf.1,live,pf.2⟩
  exact ⟨order,(particle_line_reports w kc lp two three four order i).mpr ⟨index,F',pf,live,weight⟩⟩


/-- At a live product in the span, both the reported counts and their
    complementary counts add. Their sum realizes the new shell report. -/
theorem particle_composition_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (pi : Position Q e o K i m) (pj : Position Q e o K j n)
    (sf : PowerSpace Q e o K i F') (sg : PowerSpace Q e o K j G')
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (prod : SectionProduct Q e o F' G' H')
    (wf : AxisWeight Q e o K L m F') (wg : AxisWeight Q e o K L n G')
    (ij : IntrinsicSum Q i j u) (mn : IntrinsicSum Q m n v)
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    Position Q e o K u v ∧ PowerSpace Q e o K u H' ∧ AxisWeight Q e o K L v H' := by
  obtain ⟨ph,wh⟩ := particle_line_add w kc two three sf sg sh prod wf wg ij mn
  obtain ⟨a,ca,_,ma,_⟩ := particle_line_gap w kc two three four pi.1 pi.2.1 pi.2.2
  obtain ⟨b,cb,_,nb,_⟩ := particle_line_gap w kc two three four pj.1 pj.2.1 pj.2.2
  obtain ⟨d,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  have cv := count_add w pi.2.1 pj.2.1 mn
  have cd := count_add w ca cb ab
  have vd := raq_medial w ma nb mn ab ij
  exact ⟨⟨⟨H',sh,live,ph.2⟩,cv,(thermal_projection_iff w).mpr
    ⟨roc_nonnegative w cv,d,roc_nonnegative w cd,vd⟩⟩,ph,wh⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCompositionSum
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A reading is single-valued on attained positions and respects
    row agreement. Ask whether it adds on actual products in the span.
    Neither a primitive value nor a formula for a reading is specified. -/
def ProductReading (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (Φ : X → X → X → Prop) : Prop :=
  (∀ j i, Position Q e o K j i → ∃ a, Φ j i a ∧ ∀ b, Φ j i b → SameRow Q b a) ∧
  (∀ j i a k l b, SameRow Q j k → SameRow Q i l → SameRow Q a b → Φ j i a → Φ k l b) ∧
  ∀ F' G' H' i j m n u v a b c,
    PowerSpace Q e o K i F' → AxisWeight Q e o K L m F' →
    PowerSpace Q e o K j G' → AxisWeight Q e o K L n G' →
    SectionSpan Q e o (fun _ => True) K H' → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
    SectionProduct Q e o F' G' H' → IntrinsicSum Q i j u → IntrinsicSum Q m n v →
    Φ i m a → Φ j n b → IntrinsicSum Q a b c → Φ u v c


/-- The same product test on all three quadratic readings fails
    even for unobserved primitive values. The two squares alone force
    the mixed value to be the same as either square. -/
theorem particle_composition_obstruction (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (diff : ¬ SameRow Q p n) :
    ¬ ∃ a b, IntrinsicSum Q a a n ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b n := by
  rintro ⟨a,b,aa,ab,bb⟩
  have ba := (am_cancel w (ri_two_live w two) ((ri_double w two).mpr bb)
    ((ri_double w two).mpr aa)).mpr am_refl
  exact diff ((an_group w).single ((ag_rows w am_refl ba am_refl).mp ab) aa)


/-- A candidate constructed using a free starting step. Its coefficient
    on the transverse index is the already measured unit gap. -/
theorem particle_composition_candidate (w : rw_marked Q e o f M D₀ P) (rn : Aligned Q e n) :
    ProductReading Q e o K L (fun j i a => ∃ z, am_mul Q e o n j z ∧ IntrinsicSum Q z i a) := by
  have law := an_group w
  refine ⟨?_,?_,?_⟩
  · intro j i _
    obtain ⟨z,nj,_⟩ := am_total w rn j
    obtain ⟨a,zi⟩ := law.reversible.toProbeSum.total z i
    refine ⟨a,⟨z,nj,zi⟩,?_⟩
    rintro b ⟨y,ny,yi⟩
    exact law.single ((ag_rows w (am_congr w ny nj am_refl am_refl) am_refl am_refl).mp yi) zi
  · rintro j i a k l b jk il ab ⟨z,nj,zi⟩
    exact ⟨z,am_move w nj am_refl jk am_refl,(ag_rows w am_refl il ab).mp zi⟩
  rintro _ _ _ i j m l u v a b c _ _ _ _ _ _ _ ij ml ⟨x,nx,xm⟩ ⟨y,ny,yl⟩ ab
  obtain ⟨z,nz,_⟩ := am_total w rn u
  exact ⟨z,nz,raq_medial w xm yl (ag_distrib w ij nx ny nz) ml ab⟩


theorem particle_composition_single (Φok : ProductReading Q e o K L Φ)
    (pos : Position Q e o K j i) (ha : Φ j i a) (hb : Φ j i b) : SameRow Q a b := by
  obtain ⟨z,_,only⟩ := Φok.1 j i pos
  exact am_trans (only a ha) (am_rev (only b hb))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCompositionUnique
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The unit section supplies its own square, forcing its reading
    to vanish even though no value on constants was prescribed. -/
theorem particle_composition_constant (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (rule : ProductReading Q e o K L Φ) : Φ o o o := by
  obtain ⟨H',ph,wh,all⟩ := particle_line_constant w kc lp two three
  have pos : Position Q e o K o o :=
    (particle_line_domain w kc two three four o o).mpr (.inl ⟨am_refl,am_refl⟩)
  obtain ⟨a,ha,only⟩ := rule.1 o o pos
  have prod : SectionProduct Q e o H' H' H' := by
    intro x i j k hi hj hk
    have eq := fun {z} (h : H' x z) => particle_section_single w kc two three ph.1 (all x) h
    exact am_move w am_one_left (eq hi) (eq hj) (eq hk)
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨b,aa⟩ := law.reversible.toProbeSum.total a a
  have oo := (zero o).1
  have hb := rule.2.2 _ _ _ _ _ _ _ _ _ _ _ _ ph wh ph wh ph.1
    ⟨e,e,all e,am_one_live w⟩ prod oo oo ha ha aa
  exact rule.2.1 _ _ _ _ _ _ am_refl am_refl (law.cancel aa (zero a).2 (only b hb)) ha


/-- Agreement at the two first-order reports suffices. Each extension
    step below uses a product in the span, live at the common input.
    Exhaustion uses the entire thermal projection domain. -/
theorem particle_composition_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (left : ProductReading Q e o K L Φ) (right : ProductReading Q e o K L Ψ)
    (na : Φ e o n) (pb : Φ e e p) (na' : Ψ e o n) (pb' : Ψ e e p) :
    ∀ j i, Position Q e o K j i → ∀ z, Φ j i z ↔ Ψ j i z := by
  obtain ⟨x,H',F',G',A',B',C',D',U',V',W',_,_,_,_,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,_⟩ := particle_line_ten w kc lp two three
  let share := fun j i => ∃ z, Φ j i z ∧ Ψ j i z
  let hit := fun j i (T' : X → X → Prop) =>
    PowerSpace Q e o K j T' ∧ AxisWeight Q e o K L i T' ∧ T' x e
  have next : ∀ {F' G' H' : X → X → Prop} {i j m l u v},
      hit i m F' → hit j l G' → hit u v H' → SectionProduct Q e o F' G' H' →
      IntrinsicSum Q i j u → IntrinsicSum Q m l v → share i m → share j l → share u v := by
    rintro F' G' H' i j m l u v pa pc pd prod ij ml ⟨a,a1,a2⟩ ⟨b,b1,b2⟩
    obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
    have step : ∀ {Θ : X → X → X → Prop}, ProductReading Q e o K L Θ →
        Θ i m a → Θ j l b → Θ u v c :=
      fun rule first second => rule.2.2 _ _ _ _ _ _ _ _ _ _ _ _ pa.1 pa.2.1 pc.1 pc.2.1 pd.1.1
        ⟨x,e,pd.2.2,am_one_live w⟩ prod ij ml first second ab
    exact ⟨c,step left a1 b1,step right a2 b2⟩
  have origin : share o o := ⟨o,particle_composition_constant w kc lp two three four left,
    particle_composition_constant w kc lp two three four right⟩
  have first : share e o := ⟨n,na,na'⟩
  have second : share e e := ⟨p,pb,pb'⟩
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have aa := next hf hf ha ff two (zero o).1 first first
  have ab := next hf hg hb fg two (zero e).1 first second
  have bb := next hg hg hc gg two two second second
  have et := an_swap w three
  have aaa := next hf ha hd fa et (zero o).1 first aa
  have aab := next hf hb hu fb et (zero e).1 first ab
  have abb := next hf hc hv fc et (zero r).1 first bb
  have bbb := next hg hc hw gc et et second bb
  intro j i pos z
  have transfer : ∀ {l m}, SameRow Q j l → SameRow Q i m → share l m → (Φ j i z ↔ Ψ j i z) := by
    rintro l m jl im ⟨u,h1,h2⟩
    have p1 := left.2.1 _ _ _ _ _ _ (am_rev jl) (am_rev im) am_refl h1
    have p2 := right.2.1 _ _ _ _ _ _ (am_rev jl) (am_rev im) am_refl h2
    exact ⟨fun h => right.2.1 _ _ _ _ _ _ am_refl am_refl
      (particle_composition_single left pos p1 h) p2,
      fun h => left.2.1 _ _ _ _ _ _ am_refl am_refl (particle_composition_single right pos p2 h) p1⟩
  rcases (particle_line_domain w kc two three four j i).mp pos with
      ⟨jo,io⟩|⟨je,io|ie⟩|⟨jr,io|ie|ir⟩|⟨jt,io|ie|ir|it⟩
  · exact transfer jo io origin
  · exact transfer je io first
  · exact transfer je ie second
  · exact transfer jr io aa
  · exact transfer jr ie ab
  · exact transfer jr ir bb
  · exact transfer jt io aaa
  · exact transfer jt ie aab
  · exact transfer jt ir abb
  exact transfer jt it bbb

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCompositionSelect
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Hold the first factor at the unit reading and measure the two
    quadratic outputs. Their agreement with a reading on the varying
    factor selects exactly one product law on the attained positions. -/
theorem particle_composition_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (rn : Aligned Q e n) (gap : IntrinsicSum Q e n p)
    (sq : ∀ z, CensusGain Q e o K R' S' A' z ↔ SameRow Q z n)
    (mix : ∀ z, CensusGain Q e o K R' S' B' z ↔ SameRow Q z p) :
    (∃ Φ, ProductReading Q e o K L Φ ∧
      (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
      (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
    ∀ Φ, ProductReading Q e o K L Φ →
      (((∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
      (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ↔
        ∀ j i, Position Q e o K j i → ∀ z, Φ j i z ↔ ∃ y, am_mul Q e o n j y ∧ IntrinsicSum Q y i z) := by
  let Ψ := fun j i z => ∃ y, am_mul Q e o n j y ∧ IntrinsicSum Q y i z
  have rule : ProductReading Q e o K L Ψ := particle_composition_candidate w rn
  have dom := particle_line_domain w kc two three four
  have left : Position Q e o K e o := (dom e o).mpr (.inr (.inl ⟨am_refl,.inl am_refl⟩))
  have right : Position Q e o K e e := (dom e e).mpr (.inr (.inl ⟨am_refl,.inr am_refl⟩))
  have ne : Ψ e o n := ⟨n,am_one_right w rn,((an_group w).reversible.toProbeSum.zero (ra_origin w) n).2⟩
  have pe : Ψ e e p := ⟨n,am_one_right w rn,an_swap w gap⟩
  have low : ∀ z, Ψ e o z ↔ CensusGain Q e o K R' S' A' z := by
    intro z
    exact ⟨fun hz => (sq z).mpr (particle_composition_single rule left hz ne),
      fun hz => rule.2.1 _ _ _ _ _ _ am_refl am_refl (am_rev ((sq z).mp hz)) ne⟩
  have high : ∀ z, Ψ e e z ↔ CensusGain Q e o K R' S' B' z := by
    intro z
    exact ⟨fun hz => (mix z).mpr (particle_composition_single rule right hz pe),
      fun hz => rule.2.1 _ _ _ _ _ _ am_refl am_refl (am_rev ((mix z).mp hz)) pe⟩
  refine ⟨⟨Ψ,rule,low,high⟩,?_⟩
  intro Φ candidate
  constructor
  · rintro ⟨a,b⟩
    exact particle_composition_unique w kc lp two three four candidate rule
      ((a n).mpr ((low n).mp ne)) ((b p).mpr ((high p).mp pe)) ne pe
  intro all
  exact ⟨fun z => (all e o left z).trans (low z),fun z => (all e e right z).trans (high z)⟩


/-- The cancellation comparison for a proposed reading at a cubic
    position uses the same unit for the whole order and its projection. -/
theorem particle_composition_cubic (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o) (tn : am_mul Q e o t n g)
    (rn : Aligned Q e n) :
    (∃ y, am_mul Q e o n t y ∧ IntrinsicSum Q y i z) ↔ IntrinsicSum Q e z i := by
  have nt := aq_comm w tn rn
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  constructor
  · rintro ⟨y,ny,yi⟩
    have gi := (ag_rows w (am_congr w ny nt am_refl am_refl) am_refl am_refl).mp yi
    exact az_rotate w neg gi (zero i).1
  intro ez
  exact ⟨g,nt,az_rotate w (an_swap w neg) ez (zero z).1⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCompositionCenter
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Among all additive readings, one unit between the primitive
    positions and neutrality of the marked factor times the fixed
    quadratic recover the same two initial readings. -/
theorem particle_composition_center (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (gap : IntrinsicSum Q e n p) (balance : ∀ a b, (IntrinsicSum Q e b a ∧ ∃ c, IntrinsicSum Q b b c ∧ IntrinsicSum Q a c o) ↔
      SameRow Q a p ∧ SameRow Q b n)
    (rule : ProductReading Q e o K L Φ) :
    (Φ t e o ∧ ∀ a b, Φ e o a → Φ e e b → IntrinsicSum Q e a b) ↔ Φ e o n ∧ Φ e e p := by
  have dom := particle_line_domain w kc two three four
  have lo : Position Q e o K e o := (dom _ _).mpr (.inr (.inl ⟨am_refl,.inl am_refl⟩))
  have hi : Position Q e o K e e := (dom _ _).mpr (.inr (.inl ⟨am_refl,.inr am_refl⟩))
  have mid : Position Q e o K t e :=
    (dom _ _).mpr (.inr (.inr (.inr ⟨am_refl,.inr (.inl am_refl)⟩)))
  obtain ⟨x,_,F',G',A',_,_,_,U',_,_,_,_,_,_,hf,hg,ha,_,_,_,hu,_,_,ff,_,_,_,_,_,_,ga,_⟩ :=
    particle_line_ten w kc lp two three
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have lift : ∀ {a b c z}, Φ e o a → Φ e e b → IntrinsicSum Q a a c →
      IntrinsicSum Q b c z → Φ t e z := by
    intro a b c z fa gb aa bc
    have sq := rule.2.2 _ _ _ _ _ _ _ _ _ _ _ _ hf.1 hf.2.1 hf.1 hf.2.1 ha.1.1
      ⟨x,e,ha.2.2,am_one_live w⟩ ff two (zero o).1 fa fa aa
    exact rule.2.2 _ _ _ _ _ _ _ _ _ _ _ _ hg.1 hg.2.1 ha.1 ha.2.1 hu.1.1
      ⟨x,e,hu.2.2,am_one_live w⟩ ga (an_swap w three) (zero e).2 gb sq bc
  constructor
  · rintro ⟨neutral,step⟩
    obtain ⟨a,fa,_⟩ := rule.1 _ _ lo
    obtain ⟨b,gb,_⟩ := rule.1 _ _ hi
    have add := (an_group w).reversible.toProbeSum.total
    obtain ⟨c,aa⟩ := add a a
    obtain ⟨z,bc⟩ := add b c
    have zo := particle_composition_single rule mid (lift fa gb aa bc) neutral
    obtain ⟨bp,an'⟩ := (balance b a).mp
      ⟨step a b fa gb,c,aa,(ag_rows w am_refl am_refl zo).mp bc⟩
    exact ⟨rule.2.1 _ _ _ _ _ _ am_refl am_refl an' fa,
      rule.2.1 _ _ _ _ _ _ am_refl am_refl bp gb⟩
  rintro ⟨fn,gp⟩
  obtain ⟨_,c,nn,pc⟩ := (balance p n).mpr ⟨am_refl,am_refl⟩
  exact ⟨lift fn gp nn pc,fun _ _ fa gb => (ag_rows w am_refl
    (particle_composition_single rule lo fn fa) (particle_composition_single rule hi gp gb)).mp gap⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCompositionNeutral
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Values on the entire report domain. The only variable position
    with a zero value belongs to the cubic with one transverse factor. -/
theorem particle_composition_neutral (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (tn : am_mul Q e o t n g) (tp : am_mul Q e o t p r)
    (td : am_mul Q e o t d e) (rn : Aligned Q e n) (gap : IntrinsicSum Q e n p)
    (np : IntrinsicSum Q n p d) (dn : IntrinsicSum Q d n o)
    (rule : ProductReading Q e o K L Φ)
    (values : ∀ j i, Position Q e o K j i → ∀ z, Φ j i z ↔ ∃ y, am_mul Q e o n j y ∧ IntrinsicSum Q y i z) :
    Φ o o o ∧ Φ e o n ∧ Φ e e p ∧
    (∃ m v, IntrinsicSum Q n n m ∧ IntrinsicSum Q p p v ∧
      Φ r o m ∧ Φ r e d ∧ Φ r r v ∧ IntrinsicSum Q p m o ∧ IntrinsicSum Q n d o) ∧
    Φ t o g ∧ Φ t e o ∧ Φ t r e ∧ Φ t t r ∧
    (∀ j i, Position Q e o K j i →
      (Φ j i o ↔ (SameRow Q j o ∧ SameRow Q i o) ∨ (SameRow Q j t ∧ SameRow Q i e))) := by
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have dom := particle_line_domain w kc two three four
  have lo : ∀ {i}, SameRow Q i o ∨ SameRow Q i e →
      Position Q e o K e i := fun hi => (dom _ _).mpr (.inr (.inl ⟨am_refl,hi⟩))
  have mid : ∀ {i}, SameRow Q i o ∨ SameRow Q i e ∨ SameRow Q i r →
      Position Q e o K r i := fun hi => (dom _ _).mpr (.inr (.inr (.inl ⟨am_refl,hi⟩)))
  have top : ∀ {i}, SameRow Q i o ∨ SameRow Q i e ∨ SameRow Q i r ∨ SameRow Q i t →
      Position Q e o K t i := fun hi => (dom _ _).mpr (.inr (.inr (.inr ⟨am_refl,hi⟩)))
  have start : Position Q e o K o o := (dom _ _).mpr (.inl ⟨am_refl,am_refl⟩)
  have orig : Φ o o o := (values _ _ start o).mpr ⟨o,am_zero_right w rn,(zero o).1⟩
  have low : Φ e o n := (values _ _ (lo (.inl am_refl)) n).mpr
    ⟨n,am_one_right w rn,(zero n).2⟩
  have high : Φ e e p := (values _ _ (lo (.inr am_refl)) p).mpr
    ⟨n,am_one_right w rn,an_swap w gap⟩
  obtain ⟨m,nn⟩ := law.reversible.toProbeSum.total n n
  obtain ⟨v,pp⟩ := law.reversible.toProbeSum.total p p
  have nm := aq_comm w ((ri_double w two).mpr nn) rn
  have md := az_rotate w gap nn (an_swap w np)
  have mv := raq_medial w (an_swap w gap) (an_swap w gap) nn two pp
  have pm := az_rotate w (an_swap w np) nn dn
  have first : Φ r o m := (values _ _ (mid (.inl am_refl)) m).mpr ⟨m,nm,(zero m).2⟩
  have second : Φ r e d :=
    (values _ _ (mid (.inr (.inl am_refl))) d).mpr ⟨m,nm,an_swap w md⟩
  have third : Φ r r v := (values _ _ (mid (.inr (.inr am_refl))) v).mpr ⟨m,nm,mv⟩
  have cube : ∀ {i z}, Position Q e o K t i → IntrinsicSum Q e z i → Φ t i z :=
    fun pos sum => (values _ _ pos _).mpr ((particle_composition_cubic w neg tn rn).mpr sum)
  have aaa := cube (top (.inl am_refl)) neg
  have aab := cube (top (.inr (.inl am_refl))) (zero e).2
  have abb := cube (top (.inr (.inr (.inl am_refl)))) two
  have bbb := cube (top (.inr (.inr (.inr am_refl)))) (an_swap w three)
  refine ⟨orig,low,high,⟨m,v,nn,pp,first,second,third,pm,an_swap w dn⟩,aaa,aab,abb,bbb,?_⟩
  have nr := ri_two_live w two
  have ng := (an_axis w neg).2
  have nonzero : ∀ {a b}, am_mul Q e o t a b → (¬ SameRow Q b o) → ¬ SameRow Q a o :=
    fun mult live eq => live ((am_zero w mult).mpr (.inr eq))
  have nnz := nonzero tn ng
  have npz := nonzero tp nr
  have nz2 : ∀ {a b}, IntrinsicSum Q a a b → (¬ SameRow Q a o) → ¬ SameRow Q b o :=
    fun sum live eq => Or.elim ((am_zero w ((ri_double w two).mpr sum)).mp eq) nr live
  intro j i pos
  constructor
  · intro blank
    have test : ∀ {u l a}, SameRow Q j u → SameRow Q i l → Φ u l a → (¬ SameRow Q a o) → False :=
      fun ju il hit no => no (particle_composition_single rule pos
        (rule.2.1 _ _ _ _ _ _ (am_rev ju) (am_rev il) am_refl hit) blank)
    rcases (dom j i).mp pos with
      ⟨jo,io⟩|⟨je,io|ie⟩|⟨jr,io|ie|ir⟩|⟨jt,io|ie|ir|it⟩
    · exact .inl ⟨jo,io⟩
    · exact False.elim (test je io low nnz)
    · exact False.elim (test je ie high npz)
    · exact False.elim (test jr io first (nz2 nn nnz))
    · exact False.elim (test jr ie second (nonzero td (am_one_live w)))
    · exact False.elim (test jr ir third (nz2 pp npz))
    · exact False.elim (test jt io aaa ng)
    · exact .inr ⟨jt,ie⟩
    · exact False.elim (test jt ir abb (am_one_live w))
    exact False.elim (test jt it bbb nr)
  rintro (⟨jo,io⟩|⟨jt,ie⟩)
  · exact rule.2.1 _ _ _ _ _ _ (am_rev jo) (am_rev io) am_refl orig
  exact rule.2.1 _ _ _ _ _ _ (am_rev jt) (am_rev ie) am_refl aab

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCompositionMirror
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Actual reversals carry the reported position to its complement.
    The two additive readings then sum to one third of their common
    order. Their sum need not be zero. -/
theorem particle_composition_mirror (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (rn : Aligned Q e n) (gap : IntrinsicSum Q e n p) (np : IntrinsicSum Q n p d)
    (values : ∀ j i, Position Q e o K j i → ∀ z, Φ j i z ↔ ∃ y, am_mul Q e o n j y ∧ IntrinsicSum Q y i z) :
    ∀ j i F', Position Q e o K j i → PowerSpace Q e o K j F' →
      AxisWeight Q e o K L i F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
      ∃ m, Position Q e o K j m ∧ IntrinsicSum Q i m j ∧
        (∀ a b, Φ j i a → Φ j m b → ∀ c, IntrinsicSum Q a b c ↔ am_mul Q e o d j c) ∧
        ∀ T', ReverseReading K L T' → (∀ x y, T' x y → K x y e ∧ L x y e) →
          ∃ G', PowerSpace Q e o K j G' ∧ PartnerRead Q e o T' F' G' ∧
            (∃ x z, G' x z ∧ ¬ SameRow Q z o) ∧ AxisWeight Q e o K L m G' := by
  intro j i F' pos pf wf live
  obtain ⟨m,cm,report,im,_⟩ := particle_line_gap w kc two three four pos.1 pos.2.1 pos.2.2
  have other : Position Q e o K j m := ⟨pos.1,cm,report⟩
  refine ⟨m,other,im,?_,?_⟩
  · intro a b fa fb c
    obtain ⟨x,nx,xi⟩ := (values j i pos a).mp fa
    obtain ⟨y,ny,ym⟩ := (values j m other b).mp fb
    have law := an_group w
    obtain ⟨u,uu⟩ := law.reversible.toProbeSum.total x y
    obtain ⟨v,pj,_⟩ := am_total w (an_sum_axis w am_unit rn gap) j
    have jx := ad_right w law gap am_one_left nx pj
    have yv := fun {z} (dz : am_mul Q e o d j z) => ad_right w law np ny pj dz
    have compare : ∀ {z}, am_mul Q e o d j z → IntrinsicSum Q a b z := by
      intro z dz
      have ju := az_rotate w jx uu (an_swap w (yv dz))
      exact raq_medial w uu im xi ym (an_swap w ju)
    constructor
    · intro ab
      obtain ⟨z,dz,_⟩ := am_total w (an_sum_axis w rn (ad_axis w pj) np) j
      exact am_move w dz am_refl am_refl (law.single (compare dz) ab)
    exact compare
  intro T' rev cells
  have idx := ((particle_line_reports w kc lp two three four pos.1 i).mp ⟨pos.2.1,pos.2.2⟩).1
  obtain ⟨G',sg,fg⟩ := particle_partner_span w kc lp rev pf.1
  have pg := particle_partner_preserve w kc lp two three rev cells pos.1 pf sg fg
  have gl := particle_partner_live w kc two three rev.1 sg fg live
  exact ⟨G',pg,fg,gl,particle_line_complement w kc lp two three pf pg rev cells fg wf idx cm im⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCompositionTrace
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
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- On a fixed order and transverse weight, the trace gain of one
    live representative transfers to every section. This also covers
    a blank target because the ratio is never cancelled. -/
theorem particle_composition_trace (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ord : SectionOrder Q e o K j) (idx : SectionOrder Q e o K i)
    (sf : PowerSpace Q e o K j F') (wf : AxisWeight Q e o K L i F')
    (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (sg : PowerSpace Q e o K j G') (wg : AxisWeight Q e o K L i G')
    (gain : TraceGain Q e o R' S' F' p) : TraceGain Q e o R' S' G' p := by
  obtain ⟨l,ratio,_⟩ := particle_line_ratio w kc lp two three four ord sf sg live idx wf wg
  intro x y z a b c d xy xz gx gy gz bc
  obtain ⟨u,fx⟩ := (particle_span w kc two three sf.1 x).1
  obtain ⟨v,fy⟩ := (particle_span w kc two three sf.1 y).1
  obtain ⟨s,fz⟩ := (particle_span w kc two three sf.1 z).1
  obtain ⟨h,vs⟩ := (an_group w).reversible.toProbeSum.total v s
  have ld := particle_merge w vs (ratio y v b fy gy) (ratio z s c fz gz) bc
  exact raq_cross w (ratio x u a fx gx) (gain x y z u v s h xy xz fx fy fz vs) ld

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCompositionCubes
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Compare the additive reading and the independent pair response
    on every resolved cubic at the unit. A nonzero graph need not be the
    particular representative constructed from the primitive factors. -/
theorem particle_composition_cubes (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (tn : am_mul Q e o t n g) (rn : Aligned Q e n)
    (ck : TableAction K R') (dk : TableAction K S')
    (hd : PowerSpace Q e o K t D' ∧ AxisWeight Q e o K L o D' ∧ D' x e)
    (hu : PowerSpace Q e o K t U' ∧ AxisWeight Q e o K L e U' ∧ U' x e)
    (hv : PowerSpace Q e o K t V' ∧ AxisWeight Q e o K L r V' ∧ V' x e)
    (hw : PowerSpace Q e o K t W' ∧ AxisWeight Q e o K L t W' ∧ W' x e)
    (td : TraceGain Q e o R' S' D' h) (tu : TraceGain Q e o R' S' U' e)
    (tv : TraceGain Q e o R' S' V' e) (tw : TraceGain Q e o R' S' W' h)
    (values : ∀ j i, Position Q e o K j i → ∀ z, Φ j i z ↔ ∃ y, am_mul Q e o n j y ∧ IntrinsicSum Q y i z) :
    ∀ i F', Position Q e o K t i → PowerSpace Q e o K t F' →
      AxisWeight Q e o K L i F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
      (∀ z, Φ t i z ↔ IntrinsicSum Q e z i) ∧
      ((SameRow Q i o ∧ Φ t i g ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u h) ∨
       (SameRow Q i e ∧ Φ t i o ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u e) ∨
       (SameRow Q i r ∧ Φ t i e ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u e) ∨
       (SameRow Q i t ∧ Φ t i r ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u h)) := by
  intro i F' pos pf wf live
  have idx := ((particle_line_reports w kc lp two three four pos.1 i).mp pos.2).1
  have read : ∀ z, Φ t i z ↔ IntrinsicSum Q e z i :=
    fun z => (values t i pos z).trans (particle_composition_cubic w neg tn rn)
  have fromHit : ∀ {j p} {G' : X → X → Prop}, SameRow Q i j →
      (PowerSpace Q e o K t G' ∧ AxisWeight Q e o K L j G' ∧ G' x e) →
      TraceGain Q e o R' S' G' p → ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u p := by
    rintro j p G' ij ⟨pg,wg,gx⟩ gain
    have same : AxisWeight Q e o K L i G' := by
      intro T' kt lt fix s phase
      obtain ⟨a,sa,move⟩ := wg T' kt lt fix s phase
      exact ⟨a,rpow_move w sa am_refl (am_rev ij) am_refl,move⟩
    have tf := particle_composition_trace w kc lp two three four pos.1 idx pg same
      ⟨x,e,gx,am_one_live w⟩ pf wf gain
    intro u
    have jp : JointMode Q e o K R' S' t p F' := ⟨pf,tf⟩
    exact ⟨fun got => (particle_joint_indices w kc two three ck dk
      (show JointMode Q e o K R' S' t u F' from ⟨pf,got⟩) jp live).2,
      fun up => particle_trace_row w tf up⟩
  have atRow : ∀ {z j}, SameRow Q i j → IntrinsicSum Q e z j → Φ t i z :=
    fun eq add => (read _).mpr ((ag_rows w am_refl am_refl eq).mpr add)
  refine ⟨read,?_⟩
  rcases (particle_spectrum w kc two three).mp idx with io|ie|ir|it
  · exact .inl ⟨io,atRow io neg,fromHit io hd td⟩
  · exact .inr (.inl ⟨ie,atRow ie ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2,
      fromHit ie hu tu⟩)
  · exact .inr (.inr (.inl ⟨ir,atRow ir two,fromHit ir hv tv⟩))
  exact .inr (.inr (.inr ⟨it,atRow it (an_swap w three),fromHit it hw tw⟩))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCompositionAll
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Existence and comparison for the same motions, primitive sections,
    product graphs and unit. All the alternative valuations range over
    the full domain of attained reports. -/
theorem particle_composition_all (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b)
    (td : am_mul Q e o t d e) (tp : am_mul Q e o t p r) (tn : am_mul Q e o t n g)
    (dn : IntrinsicSum Q d n o) (gap : IntrinsicSum Q e n p)
    (balance : ∀ a b, (IntrinsicSum Q e b a ∧ ∃ c, IntrinsicSum Q b b c ∧ IntrinsicSum Q a c o) ↔
      SameRow Q a p ∧ SameRow Q b n) :
    ∃ x H' F' G' A' B' C' D' U' V' W' R' S',
      let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
      hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
      hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
      SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
      SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
      TableAction K R' ∧ TableAction K S' ∧ (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
      TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧
      TraceGain Q e o R' S' V' e ∧ TraceGain Q e o R' S' W' h ∧
      (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q n) ∧
      (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
      (∀ q, CensusGain Q e o K R' S' C' q ↔ SameRow Q q n) ∧
      (∃ Φ, ProductReading Q e o K L Φ ∧
        (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
        (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
      ∀ Φ, ProductReading Q e o K L Φ →
        (((∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ↔
          (Φ t e o ∧ ∀ a b, Φ e o a → Φ e e b → IntrinsicSum Q e a b)) ∧
        (((∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ↔
          ∀ j i, Position Q e o K j i → ∀ z, Φ j i z ↔ ∃ y, am_mul Q e o n j y ∧ IntrinsicSum Q y i z) ∧
        (((∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) →
        (Φ o o o ∧ Φ e o n ∧ Φ e e p ∧
        (∃ m v, IntrinsicSum Q n n m ∧ IntrinsicSum Q p p v ∧
          Φ r o m ∧ Φ r e d ∧ Φ r r v ∧ IntrinsicSum Q p m o ∧ IntrinsicSum Q n d o) ∧
        Φ t o g ∧ Φ t e o ∧ Φ t r e ∧ Φ t t r ∧
        (∀ j i, Position Q e o K j i →
          (Φ j i o ↔ (SameRow Q j o ∧ SameRow Q i o) ∨ (SameRow Q j t ∧ SameRow Q i e)))) ∧
        (∀ j i F', Position Q e o K j i → PowerSpace Q e o K j F' →
          AxisWeight Q e o K L i F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
          ∃ m, Position Q e o K j m ∧ IntrinsicSum Q i m j ∧
            (∀ a b, Φ j i a → Φ j m b → ∀ c, IntrinsicSum Q a b c ↔ am_mul Q e o d j c) ∧
            ∀ T', ReverseReading K L T' → (∀ x y, T' x y → K x y e ∧ L x y e) →
              ∃ G', PowerSpace Q e o K j G' ∧ PartnerRead Q e o T' F' G' ∧
                (∃ x z, G' x z ∧ ¬ SameRow Q z o) ∧ AxisWeight Q e o K L m G') ∧
        (∀ i F', Position Q e o K t i → PowerSpace Q e o K t F' →
          AxisWeight Q e o K L i F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
          (∀ z, Φ t i z ↔ IntrinsicSum Q e z i) ∧
          ((SameRow Q i o ∧ Φ t i g ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u h) ∨
           (SameRow Q i e ∧ Φ t i o ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u e) ∨
           (SameRow Q i r ∧ Φ t i e ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u e) ∨
           (SameRow Q i t ∧ Φ t i r ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u h)))) := by
  obtain ⟨x,H',F',G',A',B',C',D',U',V',W',R',S',pair,first,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,ck,dk,back,dd',tu,tv,tw,sq,mix,other⟩ :=
    particle_composition_frame w kc lp two three neg opp ph tp tn
  have rn := az_diff_axis w (ad_axis w (am_reverse w td)) (ad_axis w (am_zero_left (x:=e))) dn
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,dd⟩ := add d d
  obtain ⟨u,tm,_⟩ := am_total w (ad_axis w td) m
  have ur := (an_group w).single (ag_distrib w dd td td tm) two
  have mp := (am_cancel w (roc_live w (rc_succ (count_one w) two) three) tm tp).mpr ur
  have np := az_rotate w (an_swap w dn) ((ag_rows w am_refl am_refl mp).mp dd)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1
  obtain ⟨existsRule,selected⟩ := particle_composition_select w kc lp two three four rn gap sq mix
  refine ⟨x,H',F',G',A',B',C',D',U',V',W',R',S',pair,first,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,ck,dk,back,dd',tu,tv,tw,sq,mix,other,existsRule,?_⟩
  intro Φ rule
  have compare := selected Φ rule
  have center := particle_composition_center w kc lp two three four gap balance rule
  have dom := particle_line_domain w kc two three four
  have lo : Position Q e o K e o := (dom _ _).mpr (.inr (.inl ⟨am_refl,.inl am_refl⟩))
  have hi : Position Q e o K e e := (dom _ _).mpr (.inr (.inl ⟨am_refl,.inr am_refl⟩))
  refine ⟨⟨?_,?_⟩,compare,?_⟩
  · rintro ⟨a1,a2⟩
    exact center.mpr ⟨(a1 n).mpr ((sq n).mpr am_refl),(a2 p).mpr ((mix p).mpr am_refl)⟩
  · intro measured
    obtain ⟨left,right⟩ := center.mp measured
    exact ⟨fun z => ⟨fun hz => (sq z).mpr (particle_composition_single rule lo hz left),
      fun hz => rule.2.1 _ _ _ _ _ _ am_refl am_refl (am_rev ((sq z).mp hz)) left⟩,
      fun z => ⟨fun hz => (mix z).mpr (particle_composition_single rule hi hz right),
      fun hz => rule.2.1 _ _ _ _ _ _ am_refl am_refl (am_rev ((mix z).mp hz)) right⟩⟩
  intro measured
  have vals := compare.mp measured
  exact ⟨particle_composition_neutral w kc two three four neg tn tp td rn gap np dn rule vals,
    particle_composition_mirror w kc lp two three four rn gap np vals,
    particle_composition_cubes w kc lp two three four neg tn rn ck dk hd hu hv hw dd' tu tv tw vals⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCompositionReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The direct quadratic values fail the additive product test.
    Holding the unit reading fixed in one factor gives a different
    question, with a unique additive extension on all attained positions. -/
theorem particle_composition_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r t k g h d p n, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t d e ∧ am_mul Q e o t p r ∧ am_mul Q e o t n g ∧
      IntrinsicSum Q e n p ∧ (∃ c, IntrinsicSum Q n n c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a n ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b n) ∧
      (∃ T', ReverseReading K L T' ∧ ∀ x y, T' x y → K x y e ∧ L x y e) ∧
      (∀ j i, Position Q e o K j i ↔
        ∃ F', PowerSpace Q e o K j F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧
          SectionOrder Q e o K i ∧ AxisWeight Q e o K L i F') ∧
      (∀ i j m n F' G' H' u v,
        Position Q e o K i m → Position Q e o K j n →
        PowerSpace Q e o K i F' → PowerSpace Q e o K j G' →
        SectionSpan Q e o (fun _ => True) K H' → SectionProduct Q e o F' G' H' →
        AxisWeight Q e o K L m F' → AxisWeight Q e o K L n G' →
        IntrinsicSum Q i j u → IntrinsicSum Q m n v → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
        Position Q e o K u v ∧ PowerSpace Q e o K u H' ∧ AxisWeight Q e o K L v H') ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        (∃ z, IntrinsicSum Q b z a ∧ NormAt Q e o z t ∧
          ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L z I F R) ∧
        ∃ x H' F' G' A' B' C' D' U' V' W' R' S',
          let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
          hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
          hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
          SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
          SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
          TableAction K R' ∧ TableAction K S' ∧ (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
          TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧
          TraceGain Q e o R' S' V' e ∧ TraceGain Q e o R' S' W' h ∧
          (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q n) ∧
          (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
          (∀ q, CensusGain Q e o K R' S' C' q ↔ SameRow Q q n) ∧
          (∃ Φ, ProductReading Q e o K L Φ ∧
            (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
            (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
          ∀ Φ, ProductReading Q e o K L Φ →
            (((∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ↔
              (Φ t e o ∧ ∀ a b, Φ e o a → Φ e e b → IntrinsicSum Q e a b)) ∧
            (((∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ↔
              ∀ j i, Position Q e o K j i → ∀ z, Φ j i z ↔ ∃ y, am_mul Q e o n j y ∧ IntrinsicSum Q y i z) ∧
            (((∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) →
            (Φ o o o ∧ Φ e o n ∧ Φ e e p ∧
            (∃ m v, IntrinsicSum Q n n m ∧ IntrinsicSum Q p p v ∧
              Φ r o m ∧ Φ r e d ∧ Φ r r v ∧ IntrinsicSum Q p m o ∧ IntrinsicSum Q n d o) ∧
            Φ t o g ∧ Φ t e o ∧ Φ t r e ∧ Φ t t r ∧
            (∀ j i, Position Q e o K j i →
              (Φ j i o ↔ (SameRow Q j o ∧ SameRow Q i o) ∨ (SameRow Q j t ∧ SameRow Q i e)))) ∧
            (∀ j i F', Position Q e o K j i → PowerSpace Q e o K j F' →
              AxisWeight Q e o K L i F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
              ∃ m, Position Q e o K j m ∧ IntrinsicSum Q i m j ∧
                (∀ a b, Φ j i a → Φ j m b → ∀ c, IntrinsicSum Q a b c ↔ am_mul Q e o d j c) ∧
                ∀ T', ReverseReading K L T' → (∀ x y, T' x y → K x y e ∧ L x y e) →
                  ∃ G', PowerSpace Q e o K j G' ∧ PartnerRead Q e o T' F' G' ∧
                    (∃ x z, G' x z ∧ ¬ SameRow Q z o) ∧ AxisWeight Q e o K L m G') ∧
            (∀ i F', Position Q e o K t i → PowerSpace Q e o K t F' →
              AxisWeight Q e o K L i F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
              (∀ z, Φ t i z ↔ IntrinsicSum Q e z i) ∧
              ((SameRow Q i o ∧ Φ t i g ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u h) ∨
               (SameRow Q i e ∧ Φ t i o ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u e) ∨
               (SameRow Q i r ∧ Φ t i e ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u e) ∨
               (SameRow Q i t ∧ Φ t i r ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u h))))
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨h,opp⟩ := (an_group w).reversible.onto r o
  obtain ⟨d,p,n,td,tp,tn,_,dn,diff,gap,sum,balance⟩ := particle_third_balance w two three neg
  refine ⟨r,t,k,g,h,d,p,n,two,three,four,neg,opp,td,tp,tn,gap,sum,
    particle_composition_obstruction w two diff,particle_reverse_exists w kc lp,
    particle_composition_positions w kc lp two three four,?_,sixth_pair w,?_⟩
  · intro _ _ _ _ _ _ _ _ _ pi pj sf sg sh prod wf wg ij mn live
    exact particle_composition_product w kc two three four pi pj sf sg sh prod wf wg ij mn live
  intro a b ph
  obtain ⟨_,ca,cb,_⟩ := particle_factor_six w ph
  obtain ⟨z,bz,norm,_,graph⟩ := particle_factor_gap w kc lp two three ph
  exact ⟨ca,cb,⟨z,bz,norm,graph⟩,
    particle_composition_all w kc lp two three four neg opp ph td tp tn dn gap balance⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCenterAxis
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A single vanishing transverse entry makes the corresponding
    linear reading an eigenvector of the pullback. -/
theorem particle_center_axis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (frame : PlaneFrame Q e o e u v)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (ck : TableAction K R') (blank : ∀ z, R' v z → F' z o) :
    ∃ a, NormAt Q e o a e ∧ MotionGain Q e o R' F' a := by
  obtain ⟨p,pu⟩ := ck.onto u
  obtain ⟨lin,_⟩ := hs_action_linear w kc lp (hs_action_reverse ck)
  have pp := lin (x:=u) (u:=p) (y:=u) (v:=p) pu pu frame.2.1
  have pull : ∀ x y, R' x y → ∀ z, ap_value Q e o x p z ↔ F' y z :=
    fun x y xy z => (particle_primitive_move w kc lp ck pu x y xy z).trans (first y z).symm
  obtain ⟨z,vz⟩ := ck.total v
  obtain ⟨a,unit,ratio⟩ := particle_factor_axis w frame first
    (A':=fun x b => ap_value Q e o x p b) (fun _ _ => Iff.rfl) pp
    ((pull v z vz o).mpr (blank z vz))
  exact ⟨a,unit,fun x y i j xy fi fj => ratio x i j fi ((pull x y xy j).mpr fj)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCenterForce
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The pure cube fixes its zero line. On the complementary line the
    pure cube is nonzero and the mixed cube vanishes. Both lines are
    therefore preserved. Their phases agree at a common unit input. -/
theorem particle_center_force (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (pa : PowerSpace Q e o K r A') (pd : PowerSpace Q e o K t D') (pu : PowerSpace Q e o K t U')
    (fx : F' x e) (gx : G' x e) (dx : D' x e) (ux : U' x e)
    (ff : SectionProduct Q e o F' F' A') (fa : SectionProduct Q e o F' A' D')
    (ga : SectionProduct Q e o G' A' U')
    (ck : TableAction K R') (pure : SectionMove R' D' D') (mixed : SectionMove R' U' U') :
    ∃ a, hs_cube Q e o a e ∧ Equivalent R' (am_mul Q e o a) := by
  obtain ⟨u,v,frame,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
  have swap : PlaneFrame Q e o e v u :=
    ⟨frame.1,frame.2.2.1,frame.2.1,ap_swap w frame.2.2.2 am_star_zero⟩
  have za := particle_orbit_product_zero w kc two three pf.1 pf.1 pa.1 ff
  have zd := particle_orbit_product_zero w kc two three pf.1 pa.1 pd.1 fa
  have zu := particle_orbit_product_zero w kc two three pg.1 pa.1 pu.1 ga
  have blankF : ∀ z, R' v z → F' z o := by
    intro z vz
    have fv := (first v o).mpr swap.2.2.2
    rcases (zd z).mp ((pure vz o).mp ((zd v).mpr (.inl fv))) with l|l
    · exact l
    exact ((za z).mp l).elim (fun h => h) (fun h => h)
  have blankG : ∀ z, R' u z → G' z o := by
    intro z uz
    have gu := (second u o).mpr frame.2.2.2
    rcases (zu z).mp ((mixed uz o).mp ((zu u).mpr (.inl gu))) with l|l
    · exact l
    have du := (pure uz o).mpr ((zd z).mpr (.inr l))
    have fu := (first u e).mpr frame.2.1
    have au := particle_line_unit_product w kc two three pa.1 ff fu fu
    have de := particle_line_unit_product w kc two three pd.1 fa fu au
    exact False.elim (frame.1 (particle_section_single w kc two three pd.1 de du))
  obtain ⟨a,⟨c,star,unit⟩,fr⟩ := particle_center_axis w kc lp frame first ck blankF
  obtain ⟨b,⟨_,_,other⟩,gr⟩ := particle_center_axis w kc lp swap second ck blankG
  obtain ⟨y,xy⟩ := ck.total x
  obtain ⟨i,fi⟩ := pair.1.1 y
  obtain ⟨j,gj⟩ := pair.2.1.1 y
  have fy := particle_section_rows w kc pf.1 fi
    (am_congr w (fr x y e i xy fx fi) (am_one_right w (ad_axis w unit)) am_refl am_refl)
  have gy := particle_section_rows w kc pg.1 gj
    (am_congr w (gr x y e j xy gx gj) (am_one_right w (ad_axis w other)) am_refl am_refl)
  obtain ⟨l,al⟩ := (particle_span w kc two three pa.1 y).1
  have aa := ff y a a l fy fy al
  have ac := fa y a l e fy al ((pure xy e).mp dx)
  have bc := ga y b l e gy al ((mixed xy e).mp ux)
  have live : ¬ SameRow Q l o := fun h => am_one_live w ((am_zero w ac).mpr (.inr h))
  have ba := (am_cancel w live (am_reverse w bc) (am_reverse w ac)).mpr am_refl
  have central := hs_phase_central w kc lp star unit (R:=am_mul Q e o a) (fun _ _ => Iff.rfl)
  have self : Equivalent (am_mul Q e o a) (am_mul Q e o a) := fun _ _ => Iff.rfl
  have one := rpow_one w (ad_axis w unit)
  exact ⟨a,⟨l,aa,ac⟩,particle_factor_unique w kc lp pair ck central.1 fr gr
    (particle_joint_scalar_gain w kc two three self pf one)
    (particle_joint_scalar_gain w kc two three self pg one) am_refl ba⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCenterActions
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Distinct scalars can agree on a point only at the origin.
    Apply scalar cancellation after matching the output rows. -/
theorem particle_center_separate (w : rw_marked Q e o f M D₀ P)
    (live : ¬ SameRow Q x o) (xy : am_mul Q e o a x y) (xz : am_mul Q e o b x z) :
    SameRow Q y z ↔ SameRow Q a b := by
  constructor
  · exact fun yz => particle_action_cancel w live (am_move w xy am_refl am_refl yz) xz
  exact fun same => am_congr w xy xz same am_refl


/-- A unit cube supplies a genuine central action on both tables.
    Its action on every cubic section is the identity. -/
theorem particle_center_suffices (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (cube : hs_cube Q e o a e) (eq : Equivalent R' (am_mul Q e o a)) :
    hs_central K R' ∧ hs_central L R' ∧
      ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H' := by
  obtain ⟨b,star,unit⟩ := sixth_norm w (z:=a) ⟨e,cube,am_one_left⟩
  have central := hs_phase_central w kc lp star unit eq
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  refine ⟨central,(hs_central_both sol R').mp central,?_⟩
  intro H' ph
  obtain ⟨i,aa,ai⟩ := cube
  have pow := rpow_succ (rpow_succ (rpow_one w (ad_axis w aa)) two aa) three ai
  have gain := particle_joint_scalar_gain w kc two three eq ph pow
  intro x y xy z
  exact (particle_factor_read w kc two three ph.1 (R':=R')).mpr
    (fun x y i j xy fi fj => am_congr w am_one_left (gain x y i j xy fi fj) am_refl am_refl) xy z


/-- The three graphs below are the full kernel of the action on cubic
    sections. Both tests on the left are sections already present. -/
theorem particle_center_classify (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (pa : PowerSpace Q e o K r A') (pd : PowerSpace Q e o K t D') (pu : PowerSpace Q e o K t U')
    (fx : F' x e) (gx : G' x e) (dx : D' x e) (ux : U' x e)
    (ff : SectionProduct Q e o F' F' A') (fa : SectionProduct Q e o F' A' D')
    (ga : SectionProduct Q e o G' A' U')
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n) :
    ∀ R', (TableAction K R' ∧ SectionMove R' D' D' ∧ SectionMove R' U' U' ↔
      hs_central K R' ∧ hs_central L R' ∧
        ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ∧
      ((TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ↔
        Equivalent R' (am_mul Q e o e) ∨ Equivalent R' (am_mul Q e o m) ∨
          Equivalent R' (am_mul Q e o n)) := by
  intro R'
  have force := particle_center_force w kc lp two three pair pf pg pa pd pu fx gx dx ux ff fa ga
    (R':=R')
  have lift : ∀ a b, Equivalent R' (am_mul Q e o a) → SameRow Q a b →
      Equivalent R' (am_mul Q e o b) := by
    intro a b eq ab x y
    exact (eq x y).trans ⟨fun h => am_move w h ab am_refl am_refl,
      fun h => am_move w h (am_rev ab) am_refl am_refl⟩
  constructor
  · constructor
    · rintro ⟨ck,d,u⟩
      obtain ⟨a,cube,eq⟩ := force ck d u
      exact particle_center_suffices w kc lp two three cube eq
    rintro ⟨ck,_,fix⟩
    exact ⟨ck.1,fix D' pd,fix U' pu⟩
  constructor
  · rintro ⟨ck,fix⟩
    obtain ⟨a,cube,eq⟩ := force ck (fix D' pd) (fix U' pu)
    rcases (roots a).mp cube with ae|am|an
    · exact .inl (lift a e eq ae)
    · exact .inr (.inl (lift a m eq am))
    exact .inr (.inr (lift a n eq an))
  have done : ∀ a, hs_cube Q e o a e → Equivalent R' (am_mul Q e o a) →
      TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H' := by
    intro a cube eq
    obtain ⟨ck,_,fix⟩ := particle_center_suffices w kc lp two three cube eq
    exact ⟨ck.1,fix⟩
  rintro (eq|eq|eq)
  · exact done e ((roots e).mpr (.inl am_refl)) eq
  · exact done m ((roots m).mpr (.inr (.inl am_refl))) eq
  exact done n ((roots n).mpr (.inr (.inr am_refl))) eq

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCenterCharacter
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- At a nonzero section every gain is determined. The two nontrivial
    central gains recover the two fractional displacements. -/
theorem particle_center_character (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (td : am_mul Q e o t d e) (tp : am_mul Q e o t p r)
    (mm : am_mul Q e o m m n) (mn : am_mul Q e o m n e)
    (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n)
    (pos : Position Q e o K j i) (pf : PowerSpace Q e o K j F')
    (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (off : ∀ u, IntrinsicSum Q z u i ↔ am_mul Q e o t u j) :
    (∀ h, MotionGain Q e o (am_mul Q e o m) F' h ↔ rpow_at Q e o m j h) ∧
      (MotionGain Q e o (am_mul Q e o m) F' m ↔ IntrinsicSum Q z d i) ∧
      (MotionGain Q e o (am_mul Q e o m) F' n ↔ IntrinsicSum Q z p i) ∧
      (SectionMove (am_mul Q e o m) F' F' ↔ SameRow Q z i ∨ IntrinsicSum Q z e i) := by
  have rm := ad_axis w mm
  have z0 := rpow_zero (o:=o) rm
  have z1 := rpow_one w rm
  have z2 := rpow_succ z1 two mm
  have z3 := rpow_succ z2 three mn
  have cases' := (particle_line_domain w kc two three four j i).mp pos
  have atJ : ∃ h, rpow_at Q e o m j h := by
    rcases cases' with ⟨jo,_⟩|⟨je,_⟩|⟨jr,_⟩|⟨jt,_⟩
    · exact ⟨e,rpow_move w z0 am_refl (am_rev jo) am_refl⟩
    · exact ⟨m,rpow_move w z1 am_refl (am_rev je) am_refl⟩
    · exact ⟨n,rpow_move w z2 am_refl (am_rev jr) am_refl⟩
    exact ⟨e,rpow_move w z3 am_refl (am_rev jt) am_refl⟩
  have read : ∀ h, MotionGain Q e o (am_mul Q e o m) F' h ↔ rpow_at Q e o m j h := by
    have gain : ∀ {q}, rpow_at Q e o m j q → MotionGain Q e o (am_mul Q e o m) F' q :=
      fun pow => particle_joint_scalar_gain w kc two three (R':=am_mul Q e o m) (a:=m)
        (fun _ _ => Iff.rfl) pf pow
    intro h
    refine ⟨?_,fun pow => gain pow⟩
    intro test
    obtain ⟨x,a,fx,na⟩ := live
    obtain ⟨y,xy,_⟩ := am_total w rm x
    obtain ⟨b,fy⟩ := (particle_span w kc two three pf.1 y).1
    obtain ⟨c,pow⟩ := atJ
    exact rpow_move w pow am_refl am_refl
      (particle_action_cancel w na (gain pow x y a b xy fx fy) (test x y a b xy fx fy))
  have grade : ∀ u s, am_mul Q e o t u s → (IntrinsicSum Q z u i ↔ SameRow Q j s) := by
    intro u s ts
    exact (off u).trans ⟨fun tj => am_congr w tj ts am_refl am_refl,
      fun js => am_move w ts am_refl am_refl (am_rev js)⟩
  have fixed : SectionMove (am_mul Q e o m) F' F' ↔ rpow_at Q e o m j e := by
    refine (particle_factor_read w kc two three pf.1).trans (Iff.trans ?_ (read e))
    exact ⟨fun same x y a b xy fx fy => am_move w am_one_left am_refl am_refl
      (same x y a b xy fx fy),fun h x y a b xy fx fy =>
        am_congr w am_one_left (h x y a b xy fx fy) am_refl am_refl⟩
  have rt := ad_axis w td
  have at0 := (rc_add_zero w (x:=z) (y:=i) (a:=o) am_refl).symm.trans
    (grade o o (am_zero_right w rt))
  have at3 := grade e t (am_one_right w rt)
  refine ⟨read,(read m).trans (Iff.trans ?_ (grade d e td).symm),
    (read n).trans (Iff.trans ?_ (grade p r tp).symm),fixed.trans ?_⟩
  · refine ⟨?_,fun je => rpow_move w z1 am_refl (am_rev je) am_refl⟩
    intro pow
    rcases cases' with ⟨jo,_⟩|⟨je,_⟩|⟨jr,_⟩|⟨jt,_⟩
    · exact False.elim (me (rpow_congr w pow z0 am_refl jo))
    · exact je
    · exact False.elim (diff (rpow_congr w pow z2 am_refl jr))
    exact False.elim (me (rpow_congr w pow z3 am_refl jt))
  · refine ⟨?_,fun jr => rpow_move w z2 am_refl (am_rev jr) am_refl⟩
    intro pow
    rcases cases' with ⟨jo,_⟩|⟨je,_⟩|⟨jr,_⟩|⟨jt,_⟩
    · exact False.elim (ne (rpow_congr w pow z0 am_refl jo))
    · exact False.elim (diff (am_rev (rpow_congr w pow z1 am_refl je)))
    · exact jr
    exact False.elim (ne (rpow_congr w pow z3 am_refl jt))
  constructor
  · intro pow
    rcases cases' with ⟨jo,_⟩|⟨je,_⟩|⟨jr,_⟩|⟨jt,_⟩
    · exact .inl (at0.mpr jo)
    · exact False.elim (me (am_rev (rpow_congr w pow z1 am_refl je)))
    · exact False.elim (ne (am_rev (rpow_congr w pow z2 am_refl jr)))
    exact .inr (at3.mpr jt)
  rintro (zi|zi)
  · exact rpow_move w z0 am_refl (am_rev (at0.mp zi)) am_refl
  exact rpow_move w z3 am_refl (am_rev (at3.mp zi)) am_refl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCenterOffset
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The displacement from a product reading back to its axis index
    is measured in units of one third of the degree. -/
theorem particle_center_offset (w : rw_marked Q e o f M D₀ P)
    (td : am_mul Q e o t d e) (dn : IntrinsicSum Q d n o)
    (value : ∃ y, am_mul Q e o n j y ∧ IntrinsicSum Q y i z) :
    ∀ u, IntrinsicSum Q z u i ↔ am_mul Q e o t u j := by
  obtain ⟨y,ny,yi⟩ := value
  obtain ⟨v,dv,_⟩ := am_total w (ad_axis w (am_reverse w td)) j
  have tj : am_mul Q e o t v j := by
    obtain ⟨l,tl,_⟩ := am_total w (ad_axis w td) v
    exact am_move w tl am_refl am_refl (am_rev (am_assoc w td dv am_one_left tl))
  have vy := ad_right w (an_group w) dn dv ny am_zero_left
  have vz := an_swap w (az_rotate w vy yi (((an_group w).reversible.toProbeSum.zero (ra_origin w) i).1))
  have nt : ¬ SameRow Q t o := fun a => am_one_live w ((am_zero w td).mpr (.inl a))
  intro u
  constructor
  · intro zu
    exact am_move w tj am_refl ((an_group w).cancel vz zu am_refl) am_refl
  intro tu
  exact (ag_rows w am_refl ((am_cancel w nt tj tu).mpr am_refl) am_refl).mp vz

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCenterFrame
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Compare the central action with the product readings on the
    same witnessed frame. The quadratic census and the common cubic
    stabilizer are obtained independently before comparing their outputs. -/
theorem particle_center_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (td : am_mul Q e o t d e)
    (tp : am_mul Q e o t p r) (tn : am_mul Q e o t n g)
    (dn : IntrinsicSum Q d n o) (gap : IntrinsicSum Q e n p)
    (uu : am_mul Q e o u u v) (uv : am_mul Q e o u v e)
    (ue : ¬ SameRow Q u e) (ve : ¬ SameRow Q v e) (dist : ¬ SameRow Q u v)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s u ∨ SameRow Q s v) :
    ∃ x H' F' G' A' B' C' D' U' V' W' R' S',
          let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
          hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
          hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
          SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
          SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
          TableAction K R' ∧ TableAction K S' ∧ (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
          TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧
          TraceGain Q e o R' S' V' e ∧ TraceGain Q e o R' S' W' h ∧
          (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q n) ∧
          (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
          (∀ q, CensusGain Q e o K R' S' C' q ↔ SameRow Q q n) ∧
          (∃ Φ, ProductReading Q e o K L Φ ∧
            (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
            (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
          (∀ R', (TableAction K R' ∧ SectionMove R' D' D' ∧ SectionMove R' U' U' ↔
            hs_central K R' ∧ hs_central L R' ∧
              ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ∧
            ((TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ↔
              Equivalent R' (am_mul Q e o e) ∨ Equivalent R' (am_mul Q e o u) ∨
                Equivalent R' (am_mul Q e o v))) ∧
          ∀ Φ, ProductReading Q e o K L Φ →
            (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
            (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
            ∀ j i z, Position Q e o K j i → Φ j i z →
              (∀ c, IntrinsicSum Q z c i ↔ am_mul Q e o t c j) ∧
              ∀ J', PowerSpace Q e o K j J' → (∃ y l, J' y l ∧ ¬ SameRow Q l o) →
                (∀ l, MotionGain Q e o (am_mul Q e o u) J' l ↔ rpow_at Q e o u j l) ∧
                (MotionGain Q e o (am_mul Q e o u) J' u ↔ IntrinsicSum Q z d i) ∧
                (MotionGain Q e o (am_mul Q e o u) J' v ↔ IntrinsicSum Q z p i) ∧
                (SectionMove (am_mul Q e o u) J' J' ↔ SameRow Q z i ∨ IntrinsicSum Q z e i) := by
  obtain ⟨x,H',F',G',A',B',C',D',U',V',W',R',S',pair,first,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,ck,dk,back,dd',tu,tv,tw,sq,mix,other⟩ :=
    particle_composition_frame w kc lp two three neg opp ph tp tn
  have rn := az_diff_axis w (ad_axis w (am_reverse w td)) (ad_axis w (am_zero_left (x:=e))) dn
  obtain ⟨made,select⟩ := particle_composition_select w kc lp two three four rn gap sq mix
  have actions := particle_center_classify w kc lp two three pair hf.1 hg.1 ha.1 hd.1 hu.1
    hf.2.2 hg.2.2 hd.2.2 hu.2.2 ff fa ga roots
  refine ⟨x,H',F',G',A',B',C',D',U',V',W',R',S',pair,first,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,ck,dk,back,dd',tu,tv,tw,sq,mix,other,made,actions,?_⟩
  intro Φ rule left right j i z pos value
  have expansion := (select Φ rule).mp ⟨left,right⟩
  have off := particle_center_offset w td dn ((expansion j i pos z).mp value)
  exact ⟨off,fun _ pf live => particle_center_character w kc two three four td tp uu uv ue ve dist
    pos pf live off⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCenterRoots
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Squaring the two complementary phases produces exactly the two
    nonidentity cube roots of the unit. Negating a candidate turns the
    cube test into the previously classified negative-unit test. -/
theorem particle_center_roots (w : rw_marked Q e o f M D₀ P)
    (ph : SixthPair Q e o a b) (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n) :
    ¬ SameRow Q m e ∧ ¬ SameRow Q n e ∧ ¬ SameRow Q m n ∧
      am_mul Q e o m m n ∧ am_mul Q e o n n m ∧ am_mul Q e o m n e ∧
      ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n := by
  have opp := (an_group w).reversible.onto
  obtain ⟨g,neg⟩ := opp e o
  have rev := sixth_reverse w ph
  obtain ⟨_,bm',aa',_⟩ := particle_trace_phase w ph neg
  obtain ⟨_,an',bb',_⟩ := particle_trace_phase w rev neg
  have bm := (ag_rows w am_refl (am_congr w aa' aa am_refl am_refl) am_refl).mp bm'
  have an := (ag_rows w am_refl (am_congr w bb' bb am_refl am_refl) am_refl).mp an'
  have diff := (particle_factor_six w ph).2.2.2.1
  have na : ¬ SameRow Q a o := fun z => am_one_live w ((am_zero w ph.2.2).mpr (.inl z))
  have nb : ¬ SameRow Q b o := fun z => am_one_live w ((am_zero w rev.2.2).mpr (.inl z))
  have gg := sign_unit w neg
  have gm := sign_mul w neg bm
  have gn := sign_mul w neg an
  have mm := aq_quad w gg bb gm gm am_one_left
  have nn := aq_quad w gg aa gn gn am_one_left
  have mn := aq_quad w ph.2.2 ph.2.2 aa bb am_one_left
  refine ⟨fun me => diff ((am_cancel w na aa ph.2.2).mpr me),
    fun ne => diff (am_rev ((am_cancel w nb bb rev.2.2).mpr ne)),?_,mm,nn,mn,?_⟩
  · intro same
    have bn := (ag_rows w am_refl same am_refl).mp bm
    exact diff (an_unique w (an_swap w an) (an_swap w bn))
  intro s
  constructor
  · intro cube
    obtain ⟨y,sy⟩ := opp s o
    have ge := am_one_right w (ad_axis w gg)
    have yg := hs_cube_product w ⟨e,gg,ge⟩ cube (sign_mul w neg sy) ge
    rcases sixth_odd w ph neg yg with same|same|same
    · exact .inl (an_unique w (an_swap w ((ag_rows w am_refl same am_refl).mp sy)) (an_swap w neg))
    · exact .inr (.inr (an_unique w (an_swap w ((ag_rows w am_refl same am_refl).mp sy)) an))
    exact .inr (.inl (an_unique w (an_swap w ((ag_rows w am_refl same am_refl).mp sy)) bm))
  rintro (se|sm|sn)
  · exact ⟨e,am_move w am_one_left (am_rev se) (am_rev se) am_refl,
      am_move w am_one_left (am_rev se) am_refl am_refl⟩
  · exact ⟨n,am_move w mm (am_rev sm) (am_rev sm) am_refl,am_move w mn (am_rev sm) am_refl am_refl⟩
  exact ⟨m,am_move w nn (am_rev sn) (am_rev sn) am_refl,
    am_move w (am_reverse w mn) (am_rev sn) am_refl am_refl⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCenterFixed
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
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A nonidentity cube root fixes precisely the sum of the constant
    and cubic parts. On each scalar ray, invariance forces the linear
    and quadratic readings separately to vanish. -/
theorem particle_center_fixed (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mm : am_mul Q e o m m n) (mn : am_mul Q e o m n e)
    (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) :
    ∀ F', SectionSpan Q e o (fun _ => True) K F' →
      ∃ A' B' C' D', PowerSpace Q e o K o A' ∧ PowerSpace Q e o K e B' ∧
        PowerSpace Q e o K r C' ∧ PowerSpace Q e o K t D' ∧ RayParts Q e o F' A' B' C' D' ∧
        (SectionMove (am_mul Q e o m) F' F' ↔
          (∀ x z, B' x z → SameRow Q z o) ∧ (∀ x z, C' x z → SameRow Q z o)) ∧
        (SectionMove (am_mul Q e o m) F' F' ↔ Equivalent F' (SectionAdd Q A' D')) := by
  intro F' sf
  obtain ⟨A',B',C',D',sa,sb,sc,sd,pa,pb,pc,pd,parts,sum,_⟩ :=
    (particle_direct_sum w kc two three).1 F' sf
  let fixed := SectionMove (am_mul Q e o m) F' F'
  let zero := fun J' : X → X → Prop => ∀ x z, J' x z → SameRow Q z o
  have vanish : fixed → zero B' ∧ zero C' := by
    intro move
    have kill : ∀ {i u v}, (¬ SameRow Q i e) → am_mul Q e o e u v →
        am_mul Q e o i u v → SameRow Q u o := by
      intro i u v diff eu iu
      rcases ro_cases w u with blank|live
      · exact blank
      exact (diff (particle_action_cancel w live iu eu)).elim
    have atZero : ∀ x, B' x o ∧ C' x o := by
      intro x
      obtain ⟨_,a,b,c,d,ray⟩ := particle_span w kc two three sf x
      obtain ⟨y,mx,_⟩ := am_total w (ad_axis w mm) x
      obtain ⟨_,mb,_⟩ := am_total w (ad_axis w mm) b
      obtain ⟨_,nc,_⟩ := am_total w (ad_axis w (am_reverse w mn)) c
      have dilated := particle_dilate_law w ray mx mm mn mb nc am_one_left
      have unchanged : RayLaw Q e o F' y a b c d := by
        intro s u z sy fz
        obtain ⟨v,sx,_⟩ := am_total w (ad_axis w sy) x
        exact ray s v z sx ((move (raq_cross w sx mx sy) z).mpr fz)
      obtain ⟨_,bb,cc,_⟩ := particle_law_unique w kc two three sf unchanged dilated
      have eb := am_move w (am_one_left (e:=e) (o:=o)) am_refl am_refl bb
      have ec := am_move w (am_one_left (e:=e) (o:=o)) am_refl am_refl cc
      obtain ⟨_,bx,cx,_⟩ := parts x a b c d ray
      exact ⟨particle_section_rows w kc sb bx (kill me eb mb),
        particle_section_rows w kc sc cx (kill ne ec nc)⟩
    exact ⟨fun x _ bx => particle_section_single w kc two three sb bx (atZero x).1,
      fun x _ cx => particle_section_single w kc two three sc cx (atZero x).2⟩
  have reduce : zero B' ∧ zero C' → Equivalent F' (SectionAdd Q A' D') := by
    rintro ⟨zb,zc⟩ x z
    refine (sum x z).trans ?_
    constructor
    · rintro ⟨u,v,⟨a,c,ax,cx,ac⟩,⟨b,d,bx,dx,bd⟩,uv⟩
      have au := (rc_add_zero w (zc x c cx)).mp ac
      have dv := (rc_add_zero w (zb x b bx)).mp (an_swap w bd)
      exact ⟨u,v,particle_section_rows w kc sa ax au,particle_section_rows w kc sd dx dv,uv⟩
    rintro ⟨a,d,ax,dx,ad⟩
    obtain ⟨b,bx⟩ := (particle_span w kc two three sb x).1
    obtain ⟨c,cx⟩ := (particle_span w kc two three sc x).1
    exact ⟨a,d,⟨a,c,ax,cx,(rc_add_zero w (zc x c cx)).mpr am_refl⟩,
      ⟨b,d,bx,dx,an_swap w ((rc_add_zero w (zb x b bx)).mpr am_refl)⟩,ad⟩
  have keep : Equivalent F' (SectionAdd Q A' D') → fixed := by
    intro eq
    have rm := ad_axis w mm
    have cube := rpow_succ (rpow_succ (rpow_one w rm) two mm) three mn
    have gain := particle_trace_joint w (particle_power_gain w pa (rpow_zero rm))
      (particle_power_gain w pd cube)
    intro u v uv z
    refine (particle_factor_read w kc two three sf (R':=am_mul Q e o m)).mpr ?_ uv z
    intro x y a b xy ax by'
    obtain ⟨_,ea,fy⟩ := gain x y a xy ((eq x a).mp ax)
    exact am_trans (am_congr w am_one_left ea am_refl am_refl)
      (particle_section_single w kc two three sf ((eq y _).mpr fy) by')
  exact ⟨A',B',C',D',⟨sa,pa⟩,⟨sb,pb⟩,⟨sc,pc⟩,⟨sd,pd⟩,parts,
    ⟨vanish,fun z => keep (reduce z)⟩,⟨fun h => reduce (vanish h),keep⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCenterOrder
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Every ordering gives the same pointwise graph. Whenever an
    intermediate product is in the span, either outer multiplication
    tests exactly that graph on any proposed section. No factor is
    cancelled, so blank readings are included. -/
theorem particle_center_order (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∀ F' G' H', SectionSpan Q e o (fun _ => True) K F' →
      SectionSpan Q e o (fun _ => True) K G' → SectionSpan Q e o (fun _ => True) K H' →
      let order := fun (A B C W : X → X → Prop) =>
        (∀ x a b c i z, A x a → B x b → C x c → am_mul Q e o a b i →
          (W x z ↔ am_mul Q e o i c z)) ∧
        ∀ I D, SectionSpan Q e o (fun _ => True) K I → SectionSpan Q e o (fun _ => True) K D →
          SectionProduct Q e o A B I →
          (SectionProduct Q e o I C D ↔ Equivalent D W) ∧
          (SectionProduct Q e o C I D ↔ Equivalent D W)
      ∃ W' : X → X → Prop, (∀ x, ∃ z, W' x z) ∧ order F' G' H' W' ∧ order G' F' H' W' ∧
        order G' H' F' W' ∧ order H' G' F' W' ∧ order H' F' G' W' ∧ order F' H' G' W' := by
  intro F' G' H' sf sg sh
  let W := fun x z => ∃ a b c i, F' x a ∧ G' x b ∧ H' x c ∧ am_mul Q e o a b i ∧ am_mul Q e o i c z
  let span := SectionSpan Q e o (fun _ => True) K
  let read := fun (A B C : X → X → Prop) =>
    ∀ x a b c i z, A x a → B x b → C x c → am_mul Q e o a b i → (W x z ↔ am_mul Q e o i c z)
  have total : ∀ {A}, span A → ∀ x, ∃ a, A x a := by
    intro A sa x
    exact (particle_span w kc two three sa x).1
  have start : read F' G' H' := by
    intro x a b c i z ax bx cx ab
    refine ⟨?_,fun iz => ⟨a,b,c,i,ax,bx,cx,ab,iz⟩⟩
    rintro ⟨_,_,_,_,fx,gx,hx,fg,iz⟩
    have same := am_congr w fg ab (particle_section_single w kc two three sf fx ax)
      (particle_section_single w kc two three sg gx bx)
    exact am_move w iz same (particle_section_single w kc two three sh hx cx) am_refl
  have swap : ∀ {A B C}, span A → read A B C → read B A C := by
    intro A B C sa law x b a c i z bx ax cx ba
    exact law x a b c i z ax bx cx (aq_comm w ba (particle_section_aligned w kc sa ax))
  have rotate : ∀ {A B C}, span A → span C → read A B C → read B C A := by
    intro A B C sa sc law x b c a j z bx cx ax bc
    have ra := particle_section_aligned w kc sa ax
    have rj := am_closed w bc (particle_section_aligned w kc sc cx)
    obtain ⟨i,ab,_⟩ := am_total w ra b
    exact (law x a b c i z ax bx cx ab).trans
      ⟨fun iz => aq_comm w (particle_reassociate w ab bc iz) rj,
        fun jz => am_compose w ab bc (aq_comm w jz ra)⟩
  have certify : ∀ {A B C}, span A → span B → span C → read A B C →
      ∀ I D, span I → span D → SectionProduct Q e o A B I →
        (SectionProduct Q e o I C D ↔ Equivalent D W) ∧
        (SectionProduct Q e o C I D ↔ Equivalent D W) := by
    intro A B C sa sb sc law I D si sd prod
    have same : SectionProduct Q e o I C D ↔ Equivalent D W := by
      constructor
      · intro outer x z
        obtain ⟨a,ax⟩ := total sa x
        obtain ⟨b,bx⟩ := total sb x
        obtain ⟨c,cx⟩ := total sc x
        obtain ⟨i,ix⟩ := total si x
        have test := law x a b c i z ax bx cx (prod x a b i ax bx ix)
        refine ⟨fun dz => test.mpr (outer x i c z ix cx dz),?_⟩
        intro wz
        obtain ⟨d,dx⟩ := total sd x
        exact particle_section_rows w kc sd dx
          (am_congr w (outer x i c d ix cx dx) (test.mp wz) am_refl am_refl)
      intro eq x i c z ix cx dz
      obtain ⟨a,ax⟩ := total sa x
      obtain ⟨b,bx⟩ := total sb x
      exact (law x a b c i z ax bx cx (prod x a b i ax bx ix)).mp ((eq x z).mp dz)
    have flip : SectionProduct Q e o C I D ↔ SectionProduct Q e o I C D :=
      ⟨fun p x i c z ix cx dz => aq_comm w (p x c i z cx ix dz) (particle_section_aligned w kc si ix),
        fun p x c i z cx ix dz => aq_comm w (p x i c z ix cx dz) (particle_section_aligned w kc sc cx)⟩
    exact ⟨same,flip.trans same⟩
  have ghf := rotate sf sh start
  have hfg := rotate sg sf ghf
  refine ⟨W,?_,⟨start,certify sf sg sh start⟩,
    ⟨swap sf start,certify sg sf sh (swap sf start)⟩,⟨ghf,certify sg sh sf ghf⟩,
    ⟨swap sg ghf,certify sh sg sf (swap sg ghf)⟩,⟨hfg,certify sh sf sg hfg⟩,
    ⟨swap sh hfg,certify sf sh sg (swap sh hfg)⟩⟩
  intro x
  obtain ⟨a,ax⟩ := total sf x
  obtain ⟨b,bx⟩ := total sg x
  obtain ⟨c,cx⟩ := total sh x
  obtain ⟨i,ab,_⟩ := am_total w (particle_section_aligned w kc sf ax) b
  obtain ⟨z,iz,_⟩ := am_total w (am_closed w ab (particle_section_aligned w kc sg bx)) c
  exact ⟨z,a,b,c,i,ax,bx,cx,ab,iz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCenterReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Full stabilizer on the cubic span, its fixed sections, and its
    characters on the same positions measured by additive composition. -/
theorem particle_center_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=

      ∃ r t k g h d p n, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t d e ∧ am_mul Q e o t p r ∧ am_mul Q e o t n g ∧
      IntrinsicSum Q e n p ∧ (∃ c, IntrinsicSum Q n n c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a n ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b n) ∧
      (∃ T', ReverseReading K L T' ∧ ∀ x y, T' x y → K x y e ∧ L x y e) ∧
      (∀ j i, Position Q e o K j i ↔
        ∃ F', PowerSpace Q e o K j F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧
          SectionOrder Q e o K i ∧ AxisWeight Q e o K L i F') ∧
      (∀ F' G' H', SectionSpan Q e o (fun _ => True) K F' →
          SectionSpan Q e o (fun _ => True) K G' → SectionSpan Q e o (fun _ => True) K H' →
          let order := fun (A B C W : X → X → Prop) =>
            (∀ x a b c i z, A x a → B x b → C x c → am_mul Q e o a b i →
              (W x z ↔ am_mul Q e o i c z)) ∧
            ∀ I D, SectionSpan Q e o (fun _ => True) K I → SectionSpan Q e o (fun _ => True) K D →
              SectionProduct Q e o A B I →
              (SectionProduct Q e o I C D ↔ Equivalent D W) ∧
              (SectionProduct Q e o C I D ↔ Equivalent D W)
          ∃ W' : X → X → Prop, (∀ x, ∃ z, W' x z) ∧ order F' G' H' W' ∧ order G' F' H' W' ∧
            order G' H' F' W' ∧ order H' G' F' W' ∧ order H' F' G' W' ∧ order F' H' G' W') ∧
      (∀ x a b y z, ¬ SameRow Q x o → am_mul Q e o a x y → am_mul Q e o b x z →
        (SameRow Q y z ↔ SameRow Q a b)) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        (∃ z, IntrinsicSum Q b z a ∧ NormAt Q e o z t ∧
          ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L z I F R) ∧
        ∃ u v, am_mul Q e o a a u ∧ am_mul Q e o b b v ∧
        ¬ SameRow Q u e ∧ ¬ SameRow Q v e ∧ ¬ SameRow Q u v ∧
        am_mul Q e o u u v ∧ am_mul Q e o v v u ∧ am_mul Q e o u v e ∧
        (∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s u ∨ SameRow Q s v) ∧
        (∀ s, hs_cube Q e o s e → hs_central K (am_mul Q e o s) ∧
          hs_central L (am_mul Q e o s) ∧
          ∀ H', PowerSpace Q e o K t H' → SectionMove (am_mul Q e o s) H' H') ∧
        (∀ F', SectionSpan Q e o (fun _ => True) K F' →
          ∃ A' B' C' D', PowerSpace Q e o K o A' ∧ PowerSpace Q e o K e B' ∧
            PowerSpace Q e o K r C' ∧ PowerSpace Q e o K t D' ∧ RayParts Q e o F' A' B' C' D' ∧
            (SectionMove (am_mul Q e o u) F' F' ↔
              (∀ x z, B' x z → SameRow Q z o) ∧ (∀ x z, C' x z → SameRow Q z o)) ∧
            (SectionMove (am_mul Q e o u) F' F' ↔ Equivalent F' (SectionAdd Q A' D'))) ∧
        ∃ x H' F' G' A' B' C' D' U' V' W' R' S',
          let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
          hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
          hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
          SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
          SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
          TableAction K R' ∧ TableAction K S' ∧ (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
          TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧
          TraceGain Q e o R' S' V' e ∧ TraceGain Q e o R' S' W' h ∧
          (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q n) ∧
          (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
          (∀ q, CensusGain Q e o K R' S' C' q ↔ SameRow Q q n) ∧
          (∃ Φ, ProductReading Q e o K L Φ ∧
            (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
            (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
          (∀ R', (TableAction K R' ∧ SectionMove R' D' D' ∧ SectionMove R' U' U' ↔
            hs_central K R' ∧ hs_central L R' ∧
              ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ∧
            ((TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ↔
              Equivalent R' (am_mul Q e o e) ∨ Equivalent R' (am_mul Q e o u) ∨
                Equivalent R' (am_mul Q e o v))) ∧
          ∀ Φ, ProductReading Q e o K L Φ →
            (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
            (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
            ∀ j i z, Position Q e o K j i → Φ j i z →
              (∀ c, IntrinsicSum Q z c i ↔ am_mul Q e o t c j) ∧
              ∀ J', PowerSpace Q e o K j J' → (∃ y l, J' y l ∧ ¬ SameRow Q l o) →
                (∀ l, MotionGain Q e o (am_mul Q e o u) J' l ↔ rpow_at Q e o u j l) ∧
                (MotionGain Q e o (am_mul Q e o u) J' u ↔ IntrinsicSum Q z d i) ∧
                (MotionGain Q e o (am_mul Q e o u) J' v ↔ IntrinsicSum Q z p i) ∧
                (SectionMove (am_mul Q e o u) J' J' ↔ SameRow Q z i ∨ IntrinsicSum Q z e i)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨h,opp⟩ := (an_group w).reversible.onto r o
  obtain ⟨d,p,n,td,tp,tn,_,dn,diff,gap,sum,_⟩ := particle_third_balance w two three neg
  refine ⟨r,t,k,g,h,d,p,n,two,three,four,neg,opp,td,tp,tn,gap,sum,
    particle_composition_obstruction w two diff,particle_reverse_exists w kc lp,
    particle_composition_positions w kc lp two three four,particle_center_order w kc two three,
    fun _ _ _ _ _ live xy xz => particle_center_separate w live xy xz,sixth_pair w,?_⟩
  intro a b ph
  obtain ⟨_,ca,cb,_⟩ := particle_factor_six w ph
  obtain ⟨z,bz,norm,_,graph⟩ := particle_factor_gap w kc lp two three ph
  obtain ⟨u,_,aa,_⟩ := particle_trace_phase w ph neg
  obtain ⟨v,_,bb,_⟩ := particle_trace_phase w (sixth_reverse w ph) neg
  obtain ⟨ue,ve,dist,uu,vv,uv,roots⟩ := particle_center_roots w ph aa bb
  exact ⟨ca,cb,⟨z,bz,norm,graph⟩,u,v,aa,bb,ue,ve,dist,uu,vv,uv,roots,
    fun s cube => particle_center_suffices w kc lp two three cube
      (R':=am_mul Q e o s) (fun _ _ => Iff.rfl),
    particle_center_fixed w kc two three uu uv ue ve,
    particle_center_frame w kc lp two three four neg opp ph td tp tn dn gap uu uv ue ve dist roots⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingBasis
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Retain both input labels through the calculation so that both
    variable slots, the cubic tests and the measured products are on
    the very same frame. -/
theorem particle_coupling_basis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n) :
    ∃ x H' F' G' A' B' C' D' U' V' W' R' S',
          let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
          (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
          hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
          hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
          SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
          SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
          TableAction K R' ∧ TableAction K S' ∧ (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
          TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧
          TraceGain Q e o R' S' V' e ∧ TraceGain Q e o R' S' W' h ∧
          (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
          (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
          (∀ q, CensusGain Q e o K R' S' C' q ↔ SameRow Q q l) ∧
          (∃ Φ, ProductReading Q e o K L Φ ∧
            (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
            (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
          (∀ R', (TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ↔
              Equivalent R' (am_mul Q e o e) ∨ Equivalent R' (am_mul Q e o m) ∨
                Equivalent R' (am_mul Q e o n)) := by
  obtain ⟨H',p0,wh,all⟩ := particle_line_constant w kc lp two three
  obtain ⟨x,F',G',pair,first,second,fx,gx,pf,wf,pg,wg⟩ := particle_line_basis w kc lp two three
  obtain ⟨A',B',C',D',U',V',W',sa,sb,sc,sd,su,sv,sw,ff,fg,gg,fa,fb,fc,gc,ga,gb⟩ :=
    particle_line_products w kc two three first second
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oo := (zero o).1
  have oe := (zero e).1
  have er := an_swap w three
  obtain ⟨pa,wa⟩ := particle_line_add w kc two three pf pf sa ff wf wf two oo
  obtain ⟨pb,wb⟩ := particle_line_add w kc two three pf pg sb fg wf wg two oe
  obtain ⟨pc,wc⟩ := particle_line_add w kc two three pg pg sc gg wg wg two two
  obtain ⟨pd,wd⟩ := particle_line_add w kc two three pf pa sd fa wf wa er oo
  obtain ⟨pu,wu⟩ := particle_line_add w kc two three pf pb su fb wf wb er oe
  obtain ⟨pv,wv⟩ := particle_line_add w kc two three pf pc sv fc wf wc er (zero r).1
  obtain ⟨pw,ww⟩ := particle_line_add w kc two three pg pc sw gc wg wc er er
  have ax := particle_line_unit_product w kc two three sa ff fx fx
  have bx := particle_line_unit_product w kc two three sb fg fx gx
  have cx := particle_line_unit_product w kc two three sc gg gx gx
  have dx := particle_line_unit_product w kc two three sd fa fx ax
  have ux := particle_line_unit_product w kc two three su fb fx bx
  obtain ⟨R',S',test,dual,_,_,back,_,_,fr,gr,fs,gs,_⟩ :=
    particle_factor_complete w kc lp two three pair sb fg ph
  obtain ⟨_,_,_,ta,tb,tc,td,tu,tv,tw,_⟩ := particle_trace_lines w kc two three neg opp ph
    fr gr fs gs all p0.1 pf.1 pg.1 sa sb sc ff fg gg fa fb gc gb
  have sq := particle_composition_gain w kc two three test.1 dual.1 ⟨pa,ta⟩ ⟨x,e,ax,am_one_live w⟩ tl
  have mix := particle_composition_gain w kc two three test.1 dual.1 ⟨pb,tb⟩ ⟨x,e,bx,am_one_live w⟩ tp
  have other := particle_composition_gain w kc two three test.1 dual.1 ⟨pc,tc⟩ ⟨x,e,cx,am_one_live w⟩ tl
  have acts := particle_center_classify w kc lp two three pair pf pg pa pd pu fx gx dx ux ff fa ga roots
  exact ⟨x,H',F',G',A',B',C',D',U',V',W',R',S',pair,first,second,all,
    ⟨p0,wh,all x⟩,⟨pf,wf,fx⟩,⟨pg,wg,gx⟩,⟨pa,wa,ax⟩,⟨pb,wb,bx⟩,⟨pc,wc,cx⟩,
    ⟨pd,wd,dx⟩,⟨pu,wu,ux⟩,
    ⟨pv,wv,particle_line_unit_product w kc two three sv fc fx cx⟩,
    ⟨pw,ww,particle_line_unit_product w kc two three sw gc gx cx⟩,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,test.1,dual.1,back,td,tu,tv,tw,sq,mix,other,
    (particle_composition_select w kc lp two three four rl gap sq mix).1,fun T => (acts T).2⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingTest
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Keep the arguments separate. Each slice is a compact section.
    On the first argument test the origin and squaring. On both together
    test the motions invisible on every cubic. No order for the second
    argument, factorization, basis or phase is specified. -/
def Coupling (Q : X → X → Prop) (e o t : X) (K Φ : X → X → X → Prop) : Prop :=
  (∀ y, let H := fun x z => Φ x y z
    SectionSpan Q e o (fun _ => True) K H ∧ H o o ∧
      ∃ J, SectionSpan Q e o (fun _ => True) K J ∧ SectionProduct Q e o H H J) ∧
  (∀ x, SectionSpan Q e o (fun _ => True) K (Φ x)) ∧
  ∀ R, TableAction K R → (∀ F, PowerSpace Q e o K t F → SectionMove R F F) →
    ∀ x y u v, R x u → R y v → ∀ z, Φ x y z ↔ Φ u v z


/-- A common scalar invisible on the pair has opposite gains on the
    two arguments. This implication also holds at zero entries. -/
theorem particle_coupling_inverse (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mn : am_mul Q e o m n e)
    (left : ∀ y, PowerSpace Q e o K e (fun x z => Φ x y z))
    (fix : ∀ x y u v, am_mul Q e o m x u → am_mul Q e o m y v →
      ∀ z, Φ x y z ↔ Φ u v z) :
    ∀ x, MotionGain Q e o (am_mul Q e o m) (Φ x) n := by
  intro x y v a b yv fa fb
  obtain ⟨u,xu,_⟩ := am_total w (ad_axis w mn) x
  have mb := particle_joint_scalar_gain w kc two three (R':=am_mul Q e o m) (a:=m)
    (fun _ _ => Iff.rfl) (left v) (rpow_one w (ad_axis w mn)) x u b a xu fb
    ((fix x y u v xu yv a).mp fa)
  obtain ⟨c,na,_⟩ := am_total w (ad_axis w (am_reverse w mn)) a
  exact am_move w na am_refl am_refl (am_rev (am_assoc w (am_reverse w mn) mb am_one_left na))


/-- Linear and quadratic slices together reproduce every entry under
    any cube root of the unit. -/
theorem particle_coupling_keep (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (left : ∀ y, PowerSpace Q e o K e (fun x z => Φ x y z))
    (right : ∀ x, PowerSpace Q e o K r (Φ x))
    (cube : hs_cube Q e o s e) (xu : am_mul Q e o s x u) (yv : am_mul Q e o s y v) :
    ∀ z, Φ x y z ↔ Φ u v z := by
  obtain ⟨p,ss,sp⟩ := cube
  have one := rpow_one w (ad_axis w ss)
  have self : Equivalent (am_mul Q e o s) (am_mul Q e o s) := fun _ _ => Iff.rfl
  have gain := particle_joint_scalar_gain w kc two three self (left v) one
  have pair := particle_joint_scalar_gain w kc two three self (right x) (rpow_succ one two ss)
  obtain ⟨b,fb⟩ := (particle_span w kc two three (right x).1 v).1
  have agree : ∀ a c, Φ x y a → Φ u v c → SameRow Q a c := by
    intro a c fa fc
    exact am_assoc w sp (pair y v a b yv fa fb) am_one_left (gain x u b c xu fb fc)
  intro z
  constructor
  · intro fz
    obtain ⟨c,fc⟩ := (particle_span w kc two three (right u).1 v).1
    exact particle_section_rows w kc (right u).1 fc (am_rev (agree z c fz fc))
  intro fz
  obtain ⟨a,fa⟩ := (particle_span w kc two three (right x).1 y).1
  exact particle_section_rows w kc (right x).1 fa (agree a z fa fz)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingCross
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A candidate realizing independently prescribed readings on the
    two frame vectors. This expression is absent from the test. -/
def CrossEvaluation (Q : X → X → Prop) (e o : X) (F' G' H' J' : X → X → Prop)
    (x y z : X) : Prop :=
  ∃ a b, F' x a ∧ G' x b ∧
    SectionAdd Q (SectionScale Q e o a H') (SectionScale Q e o b J') y z


theorem particle_coupling_right (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (ph : PowerSpace Q e o K j H') (pj : PowerSpace Q e o K j J') (x : X) :
    PowerSpace Q e o K j (CrossEvaluation Q e o F' G' H' J' x) := by
  obtain ⟨a,fa⟩ := (particle_span w kc two three sf x).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three sg x).1
  have space := particle_power_space w kc lp j
  have linear := space.2.1
  have ah := linear.1 a _ (particle_section_aligned w kc sf fa) ph
  have bj := linear.1 b _ (particle_section_aligned w kc sg gb) pj
  refine space.2.2.1 _ _ (linear.2 _ _ ah bj) ?_
  intro y z
  constructor
  · exact fun sum => ⟨a,b,fa,gb,sum⟩
  rintro ⟨u,v,fu,gv,l,m,⟨c,hc,uc⟩,⟨d,jd,vd⟩,lm⟩
  exact ⟨l,m,⟨c,hc,am_move w uc (particle_section_single w kc two three sf fu fa) am_refl am_refl⟩,
    ⟨d,jd,am_move w vd (particle_section_single w kc two three sg gv gb) am_refl am_refl⟩,lm⟩


theorem particle_coupling_transpose (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (sj : SectionSpan Q e o (fun _ => True) K J') :
    CrossEvaluation Q e o F' G' H' J' x y z ↔ CrossEvaluation Q e o H' J' F' G' y x z := by
  constructor
  · rintro ⟨a,b,fa,gb,l,m,⟨c,hc,ac⟩,⟨d,jd,bd⟩,lm⟩
    exact ⟨c,d,hc,jd,l,m,⟨a,fa,aq_comm w ac (particle_section_aligned w kc sh hc)⟩,
      ⟨b,gb,aq_comm w bd (particle_section_aligned w kc sj jd)⟩,lm⟩
  rintro ⟨c,d,hc,jd,l,m,⟨a,fa,ca⟩,⟨b,gb,db⟩,lm⟩
  exact ⟨a,b,fa,gb,l,m,⟨c,hc,aq_comm w ca (particle_section_aligned w kc sf fa)⟩,
    ⟨d,jd,aq_comm w db (particle_section_aligned w kc sg gb)⟩,lm⟩


theorem particle_coupling_realize (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (ph : PowerSpace Q e o K r H') (pj : PowerSpace Q e o K r J') :
    let Φ := CrossEvaluation Q e o F' G' H' J'
    Coupling Q e o t K Φ ∧ Equivalent (Φ e) H' ∧ Equivalent (Φ f) J' := by
  intro Φ
  have pf := (particle_primitive_label w kc two three).mpr ⟨e,first⟩
  have pg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
  have right := particle_coupling_right w kc lp two three pf.1 pg.1 ph pj
  have left : ∀ y, PowerSpace Q e o K e (fun x z => Φ x y z) := by
    intro y
    refine (particle_power_space w kc lp e).2.2.1 _ _
      (particle_coupling_right w kc lp two three ph.1 pj.1 pf pg y) ?_
    exact fun _ _ => particle_coupling_transpose w kc ph.1 pj.1 pf.1 pg.1
  have base := particle_primitive_basis w
  have fe := (first e e).mpr base.2.1
  have go := (second e o).mpr base.2.2.2
  have fo := (first f o).mpr (ap_swap w base.2.2.2 am_star_zero)
  have ge := (second f e).mpr base.2.2.1
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have eh : ∀ y z, H' y z → Φ e y z := by
    intro y z hz
    obtain ⟨b,jb⟩ := (particle_span w kc two three pj.1 y).1
    exact ⟨e,o,fe,go,z,o,⟨z,hz,am_one_left⟩,⟨b,jb,am_zero_left⟩,(zero z).2⟩
  have fj : ∀ y z, J' y z → Φ f y z := by
    intro y z jz
    obtain ⟨a,ha⟩ := (particle_span w kc two three ph.1 y).1
    exact ⟨o,e,fo,ge,o,z,⟨a,ha,am_zero_left⟩,⟨z,jz,am_one_left⟩,(zero z).1⟩
  refine ⟨(select Φ).mpr ⟨left,right⟩,?_,?_⟩
  · intro y z
    obtain ⟨a,ha⟩ := (particle_span w kc two three ph.1 y).1
    exact ⟨fun h => particle_section_rows w kc ph.1 ha
      (particle_section_single w kc two three (right e).1 (eh y a ha) h),eh y z⟩
  intro y z
  obtain ⟨b,jb⟩ := (particle_span w kc two three pj.1 y).1
  exact ⟨fun h => particle_section_rows w kc pj.1 jb
    (particle_section_single w kc two three (right f).1 (fj y b jb) h),fj y z⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingThree
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A value calculated from the frame occurs with its given name,
    because all representatives of each output row belong to the graph. -/
theorem particle_coupling_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    {T : X → X → X → X → X → Prop}
    (sec : SectionSpan Q e o (fun _ => True) K F')
    (fit : PlaneFit Q e o F' T i j k l) (point : T x a b c d)
    (value : Blend Q e o a b c d i j k l z) : F' x z := by
  obtain ⟨_,fx,read⟩ := fit x a b c d point
  exact particle_section_rows w kc sec fx (particle_blend_same w read value)


/-- The values on the two frame elements can vary independently.
    Their rows determine the entire first-order section. -/
theorem particle_coupling_two (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∀ a b, Aligned Q e a → Aligned Q e b →
      ∃ F', PowerSpace Q e o K e F' ∧ F' e a ∧ F' f b ∧
        ∀ G', PowerSpace Q e o K e G' → G' e a → G' f b → Equivalent F' G' := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have left : BlockOne Q e o f e e o o o :=
    ⟨⟨am_unit,am_null w,o,am_zero_left,(zero e).2⟩,am_refl,am_refl⟩
  have right : BlockOne Q e o f f o e o o :=
    ⟨⟨am_null w,am_unit,f,am_one_left,(zero f).1⟩,am_refl,am_refl⟩
  have ends : ∀ {H' : X → X → Prop} {i j}, SectionSpan Q e o (fun _ => True) K H' →
      PlaneFit Q e o H' (BlockOne Q e o f) i j o o → H' e i ∧ H' f j := by
    intro H' i j sec fit
    exact ⟨particle_coupling_read w kc sec fit left
      ⟨i,o,o,o,i,o,am_one_left,am_zero_left,am_zero_left,am_zero_left,(zero i).2,(zero o).1,(zero i).2⟩,
      particle_coupling_read w kc sec fit right
      ⟨o,j,o,o,o,j,am_zero_left,am_one_left,am_zero_left,am_zero_left,(zero o).1,(zero j).2,(zero j).1⟩⟩
  intro a b ra rb
  obtain ⟨F',sf,pf,fit⟩ := (particle_block_realize w kc two three).1 a b ra rb
  obtain ⟨fe,ff⟩ := ends sf fit
  refine ⟨F',⟨sf,pf⟩,fe,ff,?_⟩
  intro G' pg ge gf
  obtain ⟨_,_,_,_,other⟩ := (particle_block_complete w kc two three pg.1).2.1 pg.2
  obtain ⟨gi,gj⟩ := ends pg.1 other
  exact particle_fit_same w kc two three _ (particle_block_one w).1 sf pg.1 fit other
    ⟨particle_section_single w kc two three pg.1 ge gi,
      particle_section_single w kc two three pg.1 gf gj,am_refl,am_refl⟩


/-- The two frame elements read the pure quadratic coefficients.
    At their sum both primitive readings are one. Subtracting the
    two pure contributions determines the mixed coefficient, with
    every triple of aligned readings attained. -/
theorem particle_coupling_three (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∃ x, IntrinsicSum Q e f x ∧ ap_value Q e o x e e ∧ ap_value Q e o x f e ∧
      ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        ∃ F', PowerSpace Q e o K r F' ∧ F' e a ∧ F' f b ∧ F' x c ∧
          ∀ G', PowerSpace Q e o K r G' → G' e a → G' f b → G' x c → Equivalent F' G' := by
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨x,ef⟩ := add e f
  obtain ⟨xe,xf⟩ := ap_coordinates w ef am_one_left am_unit
  have left : BlockTwo Q e o f e e o o o :=
    ⟨e,o,e,o,o,o,⟨am_unit,am_null w,o,am_zero_left,(zero e).2⟩,
      ⟨am_one_left,am_one_left,am_zero_left,am_one_left,am_zero_left,am_one_left,am_zero_left⟩,am_refl⟩
  have right : BlockTwo Q e o f f o o e o :=
    ⟨o,e,o,o,o,e,⟨am_null w,am_unit,f,am_one_left,(zero f).1⟩,
      ⟨am_zero_left,am_zero_left,am_one_left,am_zero_left,am_one_left,am_zero_left,am_one_left⟩,am_refl⟩
  have both : BlockTwo Q e o f x e e e o :=
    ⟨e,e,e,e,e,e,⟨am_unit,am_unit,f,am_one_left,ef⟩,
      ⟨am_one_left,am_one_left,am_one_left,am_one_left,am_one_left,am_one_left,am_one_left⟩,am_refl⟩
  have readings : ∀ {H' : X → X → Prop} {i j k}, SectionSpan Q e o (fun _ => True) K H' →
      PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      H' e i ∧ H' f k ∧ ∀ {u v}, IntrinsicSum Q i k u → IntrinsicSum Q u j v → H' x v := by
    intro H' i j k sec fit
    refine ⟨particle_coupling_read w kc sec fit left
      ⟨i,o,o,o,i,o,am_one_left,am_zero_left,am_zero_left,am_zero_left,(zero i).2,(zero o).1,(zero i).2⟩,
      particle_coupling_read w kc sec fit right
      ⟨o,o,k,o,k,o,am_zero_left,am_zero_left,am_one_left,am_zero_left,(zero k).1,(zero o).1,(zero k).2⟩,?_⟩
    intro u v ik uj
    exact particle_coupling_read w kc sec fit both
      ⟨i,j,k,o,u,j,am_one_left,am_one_left,am_one_left,am_zero_left,ik,(zero j).2,uj⟩
  refine ⟨x,ef,xe,xf,?_⟩
  intro a b c ra rb rc
  obtain ⟨u,ab⟩ := add a b
  obtain ⟨j,uj⟩ := law.reversible.onto u c
  have rj := az_diff_axis w (an_sum_axis w ra rb ab) rc uj
  obtain ⟨F',sf,pf,fit⟩ := (particle_block_realize w kc two three).2.1 a j b ra rj rb
  obtain ⟨fe,ff,fx⟩ := readings sf fit
  refine ⟨F',⟨sf,pf⟩,fe,ff,fx ab uj,?_⟩
  intro G' pg ge gf gx
  obtain ⟨_,l,_,_,_,_,other⟩ := (particle_block_complete w kc two three pg.1).2.2.1 pg.2
  obtain ⟨gi,gk,read⟩ := readings pg.1 other
  have ai := particle_section_single w kc two three pg.1 ge gi
  have bk := particle_section_single w kc two three pg.1 gf gk
  obtain ⟨_,ul⟩ := add u l
  have cv := particle_section_single w kc two three pg.1 gx (read ((ag_rows w ai bk am_refl).mp ab) ul)
  exact particle_fit_same w kc two three _ (particle_block_two w two).1 sf pg.1 fit other
    ⟨ai,law.cancel uj ul cv,bk,am_refl⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingSix
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Agreement of both full rows at the frame recovers all entries. -/
theorem particle_coupling_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (test : Coupling Q e o t K Φ) (other : Coupling Q e o t K Ψ)
    (ea : Equivalent (Φ e) (Ψ e)) (fb : Equivalent (Φ f) (Ψ f)) :
    ∀ x, Equivalent (Φ x) (Ψ x) := by
  intro x y z
  obtain ⟨a,ha⟩ := (particle_span w kc two three (test.2.1 e) y).1
  obtain ⟨b,hb⟩ := (particle_span w kc two three (test.2.1 f) y).1
  obtain ⟨_,_,_,_,uniq⟩ := particle_coupling_two w kc two three a b
    (particle_section_aligned w kc (test.2.1 e) ha) (particle_section_aligned w kc (test.2.1 f) hb)
  have l := uniq _ (((select Φ).mp test).1 y) ha hb
  have r' := uniq _ (((select Ψ).mp other).1 y) ((ea y a).mp ha) ((fb y b).mp hb)
  exact (l x z).symm.trans (r' x z)


/-- Every accepted graph has the displayed expansion on all pairs
    of inputs, with exactly its two frame rows as coefficients. -/
theorem particle_coupling_expand (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (test : Coupling Q e o t K Φ) :
    ∀ x, Equivalent (Φ x) (CrossEvaluation Q e o F' G' (Φ e) (Φ f) x) := by
  have right := ((select Φ).mp test).2
  obtain ⟨made,ea,fb⟩ := particle_coupling_realize w kc lp two three select first second
    (right e) (right f)
  exact particle_coupling_unique w kc two three select test made
    (fun y z => (ea y z).symm) (fun y z => (fb y z).symm)


/-- The two frame vectors against the three recovered probes are
    independent. Every assignment occurs and fixes the full graph. -/
theorem particle_coupling_six (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a) :
    ∃ x, IntrinsicSum Q e f x ∧ F' x e ∧ G' x e ∧
      ∀ a b c d i j, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        Aligned Q e d → Aligned Q e i → Aligned Q e j →
        ∃ Φ, Coupling Q e o t K Φ ∧ Φ e e a ∧ Φ e f b ∧ Φ e x c ∧
          Φ f e d ∧ Φ f f i ∧ Φ f x j ∧
          ∀ Ψ, Coupling Q e o t K Ψ → Ψ e e a → Ψ e f b → Ψ e x c →
            Ψ f e d → Ψ f f i → Ψ f x j → ∀ u, Equivalent (Φ u) (Ψ u) := by
  obtain ⟨x,ef,xe,xf,choose⟩ := particle_coupling_three w kc two three
  refine ⟨x,ef,(first x e).mpr xe,(second x e).mpr xf,?_⟩
  intro a b c d i j ra rb rc rd ri rj
  obtain ⟨H',ph,ha,hb,hc,left⟩ := choose a b c ra rb rc
  obtain ⟨J',pj,jd,ji,jj,right⟩ := choose d i j rd ri rj
  obtain ⟨test,ea,fb⟩ := particle_coupling_realize w kc lp two three select first second ph pj
  refine ⟨_,test,(ea e a).mpr ha,(ea f b).mpr hb,(ea x c).mpr hc,
    (fb e d).mpr jd,(fb f i).mpr ji,(fb x j).mpr jj,?_⟩
  intro Ψ other a' b' c' d' i' j'
  have rows := ((select Ψ).mp other).2
  have eh := left _ (rows e) a' b' c'
  have fj := right _ (rows f) d' i' j'
  exact particle_coupling_unique w kc two three select test other
    (fun y z => (ea y z).trans (eh y z)) (fun y z => (fb y z).trans (fj y z))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingShift
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The two coordinate products of a quadratic reading give
    consecutive triples in the same four cubic positions. The change
    of position interchanges the two partial sums of the reading. -/
theorem particle_coupling_shift_read (w : rw_marked Q e o f M D₀ P)
    (terms : PlaneTerms Q e o a b A B C D E F G)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (read : Blend Q e o A B C o i j k o z)
    (az : am_mul Q e o a z u) (bz : am_mul Q e o b z v) :
    Blend Q e o D E F G i j k o u ∧ Blend Q e o D E F G o i j k v := by
  obtain ⟨_,_,_,rd,re,rf,rg⟩ := particle_plane_aligned w terms
  obtain ⟨aa,ab,bb,aA,bA,aC,bC⟩ := terms
  have ra := ad_axis w aa
  have rb := ad_axis w bb
  have aB := raq_cross w (aq_comm w ab rb) aa bA
  have bB := raq_cross w ab bb aC
  have coeff := particle_blend_swap w ri rj rk (am_null w) read
  have left := particle_blend_scale w coeff aA aB aC (am_zero_right w ra) az
  have right := particle_blend_scale w coeff bA bB bC (am_zero_right w rb) bz
  constructor
  · obtain ⟨_,_,_,_,_,_,di,ej,fk,oo,ik,jo,sum⟩ :=
      particle_blend_swap w rd re rf (am_null w) left
    exact ⟨_,_,_,_,_,_,di,ej,fk,particle_blend_blank w rg oo,ik,jo,sum⟩
  obtain ⟨_,_,_,_,_,_,ei,fj,gk,oo,ik,jo,sum⟩ :=
    particle_blend_swap w re rf rg (am_null w) right
  exact ⟨_,_,_,_,_,_,particle_blend_blank w rd oo,ei,fj,gk,an_swap w jo,ik,an_swap w sum⟩


/-- Both cubic graphs occur inside the compact span. Their readings
    at every point agree with multiplication by the corresponding
    primitive coordinate, including where either coordinate vanishes. -/
theorem particle_coupling_shift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (ph : PowerSpace Q e o K r H')
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k) :
    ∃ U' V', PowerSpace Q e o K t U' ∧ PowerSpace Q e o K t V' ∧
      SectionProduct Q e o F' H' U' ∧ SectionProduct Q e o G' H' V' ∧
      PlaneFit Q e o U' (BlockThree Q e o f) i j k o ∧
      PlaneFit Q e o V' (BlockThree Q e o f) o i j k := by
  have make := (particle_block_realize w kc two three).2.2
  obtain ⟨U',su,pu,left⟩ := make i j k o ri rj rk (am_null w)
  obtain ⟨V',sv,pv,right⟩ := make o i j k (am_null w) ri rj rk
  have products : ∀ x, ∃ a b z u v, ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      H' x z ∧ U' x u ∧ V' x v ∧ am_mul Q e o a z u ∧ am_mul Q e o b z v := by
    intro x
    obtain ⟨a,b,point⟩ := particle_frame_at w x
    obtain ⟨A,B,C,D,E,F,G,terms⟩ := particle_plane_terms w point.1 point.2.1
    obtain ⟨z,hz,read⟩ := fit x A B C o ⟨a,b,D,E,F,G,point,terms,am_refl⟩
    obtain ⟨u,az,_⟩ := am_total w point.1 z
    obtain ⟨v,bz,_⟩ := am_total w point.2.1 z
    obtain ⟨lu,rv⟩ := particle_coupling_shift_read w terms ri rj rk read az bz
    have block : BlockThree Q e o f x D E F G := ⟨a,b,A,B,C,point,terms⟩
    obtain ⟨_,bf,ax⟩ := point.2.2
    obtain ⟨xa,xb⟩ := ap_coordinates w ax bf point.1
    exact ⟨a,b,z,u,v,xa,xb,hz,particle_coupling_read w kc su left block lu,
      particle_coupling_read w kc sv right block rv,az,bz⟩
  refine ⟨U',V',⟨su,pu⟩,⟨sv,pv⟩,?_,?_,left,right⟩
  · intro x a z u fa hz uu
    obtain ⟨_,_,_,_,_,xa,_,hx,ux,_,az,_⟩ := products x
    exact am_move w az (ap_unique w xa ((first x a).mp fa))
      (particle_section_single w kc two three ph.1 hx hz) (particle_section_single w kc two three su ux uu)
  intro x b z v gb hz vv
  obtain ⟨_,_,_,_,_,_,xb,hx,_,vx,_,bz⟩ := products x
  exact am_move w bz (ap_unique w xb ((second x b).mp gb))
    (particle_section_single w kc two three ph.1 hx hz) (particle_section_single w kc two three sv vx vv)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingDiagonal
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Restrict a separated evaluation to equal inputs. The two
    products are read on the original span. -/
theorem particle_coupling_value (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (test : Coupling Q e o t K Φ) (ph : PowerSpace Q e o K r H') (pj : PowerSpace Q e o K r J')
    (ea : Equivalent (Φ e) H') (fb : Equivalent (Φ f) J')
    (pu : PowerSpace Q e o K t U') (pv : PowerSpace Q e o K t V')
    (fh : SectionProduct Q e o F' H' U') (gj : SectionProduct Q e o G' J' V') :
    Equivalent (SectionAdd Q U' V') (fun x z => Φ x x z) := by
  obtain ⟨other,eh,fj⟩ := particle_coupling_realize w kc lp two three select first second ph pj
  have expand := particle_coupling_unique w kc two three select test other
    (fun x z => (ea x z).trans (eh x z).symm) (fun x z => (fb x z).trans (fj x z).symm)
  have pf := (particle_primitive_label w kc two three).mpr ⟨e,first⟩
  have pg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
  intro x z
  refine Iff.trans ?_ (expand x x z).symm
  constructor
  · rintro ⟨u,v,hu,hv,uv⟩
    obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
    obtain ⟨b,gb⟩ := (particle_span w kc two three pg.1 x).1
    obtain ⟨c,hc⟩ := (particle_span w kc two three ph.1 x).1
    obtain ⟨d,jd⟩ := (particle_span w kc two three pj.1 x).1
    exact ⟨a,b,fa,gb,u,v,⟨c,hc,fh x a c u fa hc hu⟩,⟨d,jd,gj x b d v gb jd hv⟩,uv⟩
  rintro ⟨a,b,fa,gb,l,m,⟨c,hc,ac⟩,⟨d,jd,bd⟩,lm⟩
  obtain ⟨u,hu⟩ := (particle_span w kc two three pu.1 x).1
  obtain ⟨v,hv⟩ := (particle_span w kc two three pv.1 x).1
  exact ⟨l,m,particle_section_rows w kc pu.1 hu (am_congr w (fh x a c u fa hc hu) ac am_refl am_refl),
    particle_section_rows w kc pv.1 hv (am_congr w (gj x b d v gb jd hv) bd am_refl am_refl),lm⟩


/-- No terms besides the two middle coefficients merge on the diagonal. -/
theorem particle_coupling_coeff (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (test : Coupling Q e o t K Φ) (ph : PowerSpace Q e o K r H') (pj : PowerSpace Q e o K r J')
    (ea : Equivalent (Φ e) H') (fb : Equivalent (Φ f) J')
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) a i j o)
    (aux : PlaneFit Q e o J' (BlockTwo Q e o f) u v d o)
    (ra : Aligned Q e a) (ri : Aligned Q e i) (rj : Aligned Q e j)
    (ru : Aligned Q e u) (rv : Aligned Q e v) (rd : Aligned Q e d)
    (iu : IntrinsicSum Q i u b) (jv : IntrinsicSum Q j v c) :
    PowerSpace Q e o K t (fun x z => Φ x x z) ∧
      SectionChart Q e o f (fun x z => Φ x x z) a b c d := by
  obtain ⟨U',_,pu,_,fh,_,fitU,_⟩ := particle_coupling_shift w kc two three first second ph fit ra ri rj
  obtain ⟨_,V',_,pv,_,gj,_,fitV⟩ := particle_coupling_shift w kc two three first second pj aux ru rv rd
  have eq := particle_coupling_value w kc lp two three select first second test ph pj ea fb pu pv fh gj
  have space := particle_power_space w kc lp t
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have chart := particle_chart_add w ((particle_block_chart w).2.2 fitU)
    ((particle_block_chart w).2.2 fitV) (zero a).2 iu jv (zero d).1
  exact ⟨space.2.2.1 _ _ (space.2.1.2 _ _ pu pv) eq,particle_chart_equiv chart eq⟩


theorem particle_coupling_diagonal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (test : Coupling Q e o t K Φ) :
    PowerSpace Q e o K t (fun x z => Φ x x z) ∧
      ∃ a i j u v d b c, SectionChart Q e o f (Φ e) a i j o ∧
        SectionChart Q e o f (Φ f) u v d o ∧ IntrinsicSum Q i u b ∧ IntrinsicSum Q j v c ∧
        SectionChart Q e o f (fun x z => Φ x x z) a b c d := by
  have right := ((select Φ).mp test).2
  obtain ⟨a,i,j,ra,ri,rj,fit⟩ :=
    (particle_block_complete w kc two three (right e).1).2.2.1 (right e).2
  obtain ⟨u,v,d,ru,rv,rd,aux⟩ :=
    (particle_block_complete w kc two three (right f).1).2.2.1 (right f).2
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,iu⟩ := add i u
  obtain ⟨c,jv⟩ := add j v
  obtain ⟨pd,chart⟩ := particle_coupling_coeff w kc lp two three select first second test
    (right e) (right f) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    fit aux ra ri rj ru rv rd iu jv
  exact ⟨pd,a,i,j,u,v,d,b,c,(particle_block_chart w (d:=o)).2.1 fit,
    (particle_block_chart w (d:=o)).2.1 aux,iu,jv,chart⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingLift
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

theorem particle_coupling_chart (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (ph : PowerSpace Q e o K j H') (pj : PowerSpace Q e o K j J')
    (ch : SectionChart Q e o f H' a b c d) (cj : SectionChart Q e o f J' a b c d) :
    Equivalent H' J' := by
  obtain ⟨_,_,_,_,_,_,_,_,known,_,test⟩ := particle_chart_complete w kc two three four order ph.1 ph.2
  exact (test J' pj.1 pj.2 a b c d cj).mpr (particle_chart_unique w kc two three ph.1 known ch)


/-- Once the diagonal and the two remaining entries in the first
    coefficient row are fixed, both coefficient rows are determined. -/
theorem particle_coupling_recover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (test : Coupling Q e o t K Φ) (other : Coupling Q e o t K Ψ)
    (eq : Equivalent (fun x z => Φ x x z) (fun x z => Ψ x x z))
    (phi : SectionChart Q e o f (Φ e) h i j o)
    (psi : SectionChart Q e o f (Ψ e) l i j o) :
    ∀ x, Equivalent (Φ x) (Ψ x) := by
  have left := ((select Φ).mp test).2
  have right := ((select Ψ).mp other).2
  obtain ⟨_,a,I,J,u,v,d,b,c,fe,ff,iu,jv,cd⟩ :=
    particle_coupling_diagonal w kc lp two three select first second test
  obtain ⟨pe,A,U,V,p,q,D,B,C,ge,gf,up,vq,ce⟩ :=
    particle_coupling_diagonal w kc lp two three select first second other
  obtain ⟨aa,bb,cc,dd⟩ := particle_chart_unique w kc two three pe.1 (particle_chart_equiv cd eq) ce
  obtain ⟨_,ii,jj,_⟩ := particle_chart_unique w kc two three (left e).1 fe phi
  obtain ⟨_,ui,vj,_⟩ := particle_chart_unique w kc two three (right e).1 ge psi
  have ix := am_trans ii (am_rev ui)
  have jy := am_trans jj (am_rev vj)
  have sameU := (an_group w).cancel ((ag_rows w ix am_refl am_refl).mp iu) up bb
  have sameV := (an_group w).cancel ((ag_rows w jy am_refl am_refl).mp jv) vq cc
  have ord : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr
    (.inr (.inr (.inl am_refl)))
  exact particle_coupling_unique w kc two three select test other
    (particle_coupling_chart w kc two three four ord (left e) (right e)
      (particle_chart_rows w fe ⟨aa,ix,jy,am_refl⟩) ge)
    (particle_coupling_chart w kc two three four ord (left f) (right f)
      (particle_chart_rows w ff ⟨sameU,sameV,dd,am_refl⟩) gf)


/-- Every cubic has exactly two independently variable scalar entries
    before restriction. The zero cubic is included. -/
theorem particle_coupling_lift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a) :
    ∀ D', PowerSpace Q e o K t D' ↔
      ∀ i j, Aligned Q e i → Aligned Q e j →
        ∃ Φ, Coupling Q e o t K Φ ∧ Equivalent (fun x z => Φ x x z) D' ∧
          (∃ a, SectionChart Q e o f (Φ e) a i j o) ∧
          ∀ Ψ, Coupling Q e o t K Ψ → Equivalent (fun x z => Ψ x x z) D' →
            (∃ b, SectionChart Q e o f (Ψ e) b i j o) → ∀ x, Equivalent (Φ x) (Ψ x) := by
  intro D'
  constructor
  · intro pd i j ri rj
    obtain ⟨a,b,c,d,ra,rb,rc,rd,fitD⟩ := (particle_block_complete w kc two three pd.1).2.2.2 pd.2
    obtain ⟨u,iu⟩ := (an_group w).reversible.onto i b
    obtain ⟨v,jv⟩ := (an_group w).reversible.onto j c
    have ru := az_diff_axis w ri rb iu
    have rv := az_diff_axis w rj rc jv
    have make := (particle_block_realize w kc two three).2.1
    obtain ⟨H',sh,qh,fit⟩ := make a i j ra ri rj
    obtain ⟨J',sj,qj,aux⟩ := make u v d ru rv rd
    have ph : PowerSpace Q e o K r H' := ⟨sh,qh⟩
    have pj : PowerSpace Q e o K r J' := ⟨sj,qj⟩
    let Φ := CrossEvaluation Q e o F' G' H' J'
    obtain ⟨test,ea,fb⟩ := particle_coupling_realize w kc lp two three select first second ph pj
    obtain ⟨pe,cs⟩ := particle_coupling_coeff w kc lp two three select first second test
      ph pj ea fb fit aux ra ri rj ru rv rd iu jv
    have ord : SectionOrder Q e o K t := (particle_spectrum w kc two three).mpr
      (.inr (.inr (.inr am_refl)))
    have eq : Equivalent (fun x z => Φ x x z) D' := particle_coupling_chart w kc two three four
      ord pe pd cs ((particle_block_chart w).2.2 fitD)
    have phi : SectionChart Q e o f (Φ e) a i j o :=
      particle_chart_equiv ((particle_block_chart w (d:=o)).2.1 fit) (fun x z => (ea x z).symm)
    refine ⟨Φ,test,eq,⟨a,phi⟩,?_⟩
    rintro Ψ other same ⟨l,psi⟩
    exact particle_coupling_recover w kc lp two three four select first second test other
      (fun x z => (eq x z).trans (same x z).symm) phi psi
  intro make
  obtain ⟨Φ,test,eq,_⟩ := make o o (am_null w) (am_null w)
  exact (particle_power_space w kc lp t).2.2.1 _ _
    (particle_coupling_diagonal w kc lp two three select first second test).1 eq

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingQuadratic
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
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- On a scalar ray the four coefficients respond by one, m, n and
    one. A nonidentity gain therefore singles out a single power.
    Compare the two actions on each coefficient before transporting
    that power to an arbitrary scalar. A zero coefficient needs no
    cancellation. -/
theorem particle_coupling_orders (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mm : am_mul Q e o m m n) (mn : am_mul Q e o m n e)
    (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    (∀ G', SectionSpan Q e o (fun _ => True) K G' →
      (MotionGain Q e o (am_mul Q e o m) G' m ↔ PowerSpace Q e o K e G')) ∧
    (∀ G', SectionSpan Q e o (fun _ => True) K G' →
      (MotionGain Q e o (am_mul Q e o m) G' n ↔ PowerSpace Q e o K r G')) := by
  have rm := ad_axis w mm
  have force : ∀ {j h}, rpow_at Q e o m j h → (¬ SameRow Q h e) →
      (SameRow Q h m → SameRow Q j e) → (SameRow Q h n → SameRow Q j r) →
      ∀ G', SectionSpan Q e o (fun _ => True) K G' →
        (MotionGain Q e o (am_mul Q e o m) G' h ↔ PowerSpace Q e o K j G') := by
    intro j h mh he linear quadratic G' sg
    constructor
    · intro gain
      refine ⟨sg,?_⟩
      intro s x y z sx gx
      obtain ⟨a,b,c,d,ray⟩ := (particle_span w kc two three sg x).2
      obtain ⟨v,mx,_⟩ := am_total w rm x
      obtain ⟨_,mb,_⟩ := am_total w rm b
      obtain ⟨_,nc,_⟩ := am_total w (ad_axis w (am_reverse w mn)) c
      have input := particle_dilate_law w ray mx mm mn mb nc am_one_left
      have rh := rpow_axis w mh
      obtain ⟨A,ha,_⟩ := am_total w rh a
      obtain ⟨B,hb,_⟩ := am_total w rh b
      obtain ⟨C,hc,_⟩ := am_total w rh c
      obtain ⟨D,hd,_⟩ := am_total w rh d
      have output : RayLaw Q e o G' v A B C D := by
        intro l u p lv gu
        obtain ⟨i,lx,_⟩ := am_total w (ad_axis w lv) x
        obtain ⟨q,gi⟩ := (particle_span w kc two three sg i).1
        exact particle_ray_scale w (ray l i q lx gi) ha hb hc hd
          (gain i u q p (raq_cross w lx mx lv) gi gu)
      obtain ⟨aa,bb,cc,dd⟩ := particle_law_unique w kc two three sg output input
      have rs := ad_axis w sx
      obtain ⟨p,rp,sp,_⟩ := rpow_total w rs (rpow_count mh)
      have carry : ∀ {i u v q k}, am_mul Q e o h u v → am_mul Q e o i u v →
          (SameRow Q h i → SameRow Q q p) → am_mul Q e o q u k → am_mul Q e o p u k := by
        intro i u v q k hu iu same qu
        rcases ro_cases w u with uo|live
        · exact am_move w (am_zero_right w rp) am_refl (am_rev uo)
            (am_rev ((am_zero w qu).mpr (.inr uo)))
        exact am_move w qu (same (particle_action_cancel w live hu iu)) am_refl am_refl
      obtain ⟨i,ss,_⟩ := am_total w rs s
      obtain ⟨q,si,_⟩ := am_total w rs i
      have one := rpow_one w rs
      have sq := rpow_succ one two ss
      obtain ⟨_,sb,_⟩ := am_total w rs b
      obtain ⟨_,ic,_⟩ := am_total w (rpow_axis w sq) c
      obtain ⟨_,qd,_⟩ := am_total w (am_closed w si (rpow_axis w sq)) d
      have pa := carry (am_move w ha am_refl am_refl aa) am_one_left
        (fun eq => (he eq).elim) am_one_left
      have pb := carry (am_move w hb am_refl am_refl bb) mb
        (fun eq => am_rev (rpow_congr w sp one am_refl (linear eq))) sb
      have pc := carry (am_move w hc am_refl am_refl cc) nc
        (fun eq => am_rev (rpow_congr w sp sq am_refl (quadratic eq))) ic
      have pd := carry (am_move w hd am_refl am_refl dd) am_one_left
        (fun eq => (he eq).elim) qd
      obtain ⟨_,pz,_⟩ := am_total w rp z
      obtain ⟨u,gy⟩ := (particle_span w kc two three sg y).1
      have scaled := particle_ray_scale w (ray e x z am_one_left gx) pa pb pc pd pz
      have moved := particle_dilate_law w ray sx ss si sb ic qd e y u am_one_left gy
      exact ⟨p,u,sp,am_move w pz am_refl am_refl (particle_ray_same w scaled moved),gy⟩
    intro pg
    exact particle_joint_scalar_gain w kc two three (R':=am_mul Q e o m)
      (a:=m) (fun _ _ => Iff.rfl) pg mh
  have one := rpow_one w rm
  exact ⟨force one me (fun _ => am_refl) (fun eq => (diff eq).elim),
    force (rpow_succ one two mm) ne (fun eq => (diff (am_rev eq)).elim) (fun _ => am_refl)⟩


theorem particle_coupling_linear (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mm : am_mul Q e o m m n) (mn : am_mul Q e o m n e)
    (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    ∀ G', SectionSpan Q e o (fun _ => True) K G' →
      (MotionGain Q e o (am_mul Q e o m) G' m ↔ PowerSpace Q e o K e G') :=
  (particle_coupling_orders w kc two three mm mn me ne diff).1


theorem particle_coupling_quadratic (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mm : am_mul Q e o m m n) (mn : am_mul Q e o m n e)
    (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    ∀ G', SectionSpan Q e o (fun _ => True) K G' →
      (MotionGain Q e o (am_mul Q e o m) G' n ↔ PowerSpace Q e o K r G') :=
  (particle_coupling_orders w kc two three mm mn me ne diff).2

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingSelect
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The origin and square test in one argument and the simultaneous
    return test together force the orders of both arguments. -/
theorem particle_coupling_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mm : am_mul Q e o m m n) (mn : am_mul Q e o m n e)
    (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n)
    (actions : ∀ R', (TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ↔
      Equivalent R' (am_mul Q e o e) ∨ Equivalent R' (am_mul Q e o m) ∨
        Equivalent R' (am_mul Q e o n)) :
    ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)) := by
  intro Φ
  constructor
  · rintro ⟨test,span,fix⟩
    have left : ∀ y, PowerSpace Q e o K e (fun x z => Φ x y z) :=
      fun y => (particle_square_exact w kc two three (test y).1).mp (test y).2
    obtain ⟨ck,all⟩ := (actions (am_mul Q e o m)).mpr (.inr (.inl (fun _ _ => Iff.rfl)))
    have gain := particle_coupling_inverse w kc two three mn left (fix _ ck all)
    exact ⟨left,fun x =>
      (particle_coupling_quadratic w kc two three mm mn me ne diff _ (span x)).mp (gain x)⟩
  rintro ⟨left,right⟩
  refine ⟨fun y => ⟨(left y).1,
    (particle_square_exact w kc two three (left y).1).mpr (left y)⟩,
    fun x => (right x).1,?_⟩
  intro R' ck invis x y u v xu yv
  have keep : ∀ s, hs_cube Q e o s e → Equivalent R' (am_mul Q e o s) →
      ∀ z, Φ x y z ↔ Φ u v z :=
    fun s cube eq => particle_coupling_keep w kc two three left right cube
      ((eq x u).mp xu) ((eq y v).mp yv)
  rcases (actions R').mp ⟨ck,invis⟩ with eq|eq|eq
  · exact keep e ⟨e,am_one_left,am_one_left⟩ eq
  · exact keep m ⟨n,mm,mn⟩ eq
  have nn := am_compose w mm mn (am_one_right w (ad_axis w mm))
  exact keep n ⟨m,nn,am_reverse w mn⟩ eq

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingOverlap
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- On a common scaling order the chart through the first unit
    determines the full section. This recovers the missing axis
    after cancellation on the chart. -/
theorem particle_coupling_slice (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (sg : PowerSpace Q e o K j G')
    (agree : ∀ x z, ap_value Q e o x e e → F' x z → G' x z) : Equivalent F' G' := by
  obtain ⟨k,four⟩ := (an_group w).reversible.toProbeSum.total t e
  obtain ⟨a,b,c,d,_,_,_,_,chart,_,test⟩ :=
    particle_chart_complete w kc two three four order sf.1 sf.2
  have read : SectionChart Q e o f G' a b c d := by
    rintro s x ⟨re,rs,y,sy,ey⟩
    obtain ⟨z,fz,val⟩ := chart s x ⟨re,rs,y,sy,ey⟩
    exact ⟨z,agree x z (ap_coordinates w ey sy re).1 fz,val⟩
  exact (test G' sg.1 sg.2 a b c d read).mpr ⟨am_refl,am_refl,am_refl,am_refl⟩


/-- The two ways to form a cubic agree exactly when the quadratics
    have one common linear quotient after exchanging the frame factors.
    Neither quadratic is required to be live. -/
theorem particle_coupling_overlap (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (ph : PowerSpace Q e o K r H') (pj : PowerSpace Q e o K r J') :
    (∀ x a b c d z, F' x a → G' x b → H' x c → J' x d →
      am_mul Q e o a c z → am_mul Q e o b d z) ↔
    ∃ Z', PowerSpace Q e o K e Z' ∧ SectionProduct Q e o G' Z' H' ∧
      SectionProduct Q e o F' Z' J' ∧ ∀ W', PowerSpace Q e o K e W' →
        SectionProduct Q e o G' W' H' → SectionProduct Q e o F' W' J' → Equivalent Z' W' := by
  constructor
  · intro eq
    have frame := particle_primitive_basis w
    have fo := (first f o).mpr (ap_swap w frame.2.2.2 am_star_zero)
    have ge := (second f e).mpr frame.2.2.1
    have jo : J' f o := by
      obtain ⟨c,hc⟩ := (particle_span w kc two three ph.1 f).1
      obtain ⟨d,jd⟩ := (particle_span w kc two three pj.1 f).1
      have ed := eq f o e c d o fo ge hc jd am_zero_left
      exact particle_section_rows w kc pj.1 jd (am_congr w am_one_left ed am_refl am_refl)
    obtain ⟨v,div⟩ := particle_factor_divide w kc two three pj jo
    let Z' := fun x a => ap_value Q e o x v a
    have pz := (particle_primitive_label w kc two three (F':=Z')).mpr ⟨v,fun _ _ => Iff.rfl⟩
    have fz : SectionProduct Q e o F' Z' J' :=
      fun x a b c fa zb jc => div x a b c ((first x a).mp fa) zb jc
    have pg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
    obtain ⟨U',pu,gu⟩ := particle_product_make w kc two three pg pz
    have order : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr
      (.inr (.inr (.inl am_refl)))
    have same : Equivalent H' U' := by
      refine particle_coupling_slice w kc two three order ph pu ?_
      intro x c xe hc
      have fe := (first x e).mpr xe
      obtain ⟨b,gb⟩ := (particle_span w kc two three pg.1 x).1
      obtain ⟨d,jd⟩ := (particle_span w kc two three pj.1 x).1
      obtain ⟨i,zi⟩ := (particle_span w kc two three pz.1 x).1
      obtain ⟨z,uz⟩ := (particle_span w kc two three pu.1 x).1
      have id' := am_congr w am_one_left (fz x e i d fe zi jd) am_refl am_refl
      have bd := eq x e b c d c fe gb hc jd am_one_left
      exact particle_section_rows w kc pu.1 uz (am_congr w (gu x b i z gb zi uz) bd am_refl id')
    refine ⟨Z',pz,fun x a b c ga zb hc => gu x a b c ga zb ((same x c).mp hc),fz,?_⟩
    intro W' pw _ fw
    have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
    refine particle_coupling_slice w kc two three one pz pw ?_
    intro x i xe zi
    have fe := (first x e).mpr xe
    obtain ⟨d,jd⟩ := (particle_span w kc two three pj.1 x).1
    obtain ⟨p,wp⟩ := (particle_span w kc two three pw.1 x).1
    exact particle_section_rows w kc pw.1 wp ((am_cancel w (am_one_live w)
      (fw x e p d fe wp jd) (fz x e i d fe zi jd)).mpr am_refl)
  rintro ⟨Z',pz,gz,fz,_⟩ x a b c d z fa gb hc jd ac
  obtain ⟨i,zi⟩ := (particle_span w kc two three pz.1 x).1
  exact raq_cross w (fz x a i d fa zi jd) (gz x b i c gb zi hc) ac

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingHidden
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The two degrees of freedom invisible on the diagonal together
    form one linear section. In the two coefficient rows the same
    section occurs with opposite signs and exchanged frame factors. -/
theorem particle_coupling_hidden (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o) :
    ∀ Φ, Coupling Q e o t K Φ →
      ((∀ x, Φ x x o) ↔
        ∃ Z', PowerSpace Q e o K e Z' ∧ SectionProduct Q e o G' Z' (Φ e) ∧
          SectionProduct Q e o F' Z' (SectionScale Q e o g (Φ f)) ∧
          ∀ W', PowerSpace Q e o K e W' → SectionProduct Q e o G' W' (Φ e) →
            SectionProduct Q e o F' W' (SectionScale Q e o g (Φ f)) → Equivalent Z' W') := by
  intro Φ test
  have right := ((select Φ).mp test).2
  have ph := right e
  have pj := right f
  have rg := ad_axis w (sign_unit w neg)
  have pn := (particle_power_space w kc lp r).2.1.1 g _ rg pj
  have expand := particle_coupling_expand w kc lp two three select first second test
  have pf := (particle_primitive_label w kc two three).mpr ⟨e,first⟩
  have pg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
  refine Iff.trans ?_ (particle_coupling_overlap w kc two three first second ph pn)
  constructor
  · intro blank x a b c d z fa gb hc jd ac
    obtain ⟨i,j,fi,gj,s,t',⟨u,hu,iu⟩,⟨v,jv,jm⟩,st⟩ := (expand x x o).mp (blank x)
    have sz := am_congr w iu ac (particle_section_single w kc two three pf.1 fi fa)
      (particle_section_single w kc two three ph.1 hu hc)
    obtain ⟨p,gp,_⟩ := am_total w rg v
    have bd := raq_cross w gp jm (sign_mul w neg (an_swap w st))
    exact am_move w bd (particle_section_single w kc two three pg.1 gj gb)
      (particle_section_single w kc two three pn.1 ⟨v,jv,gp⟩ jd) sz
  intro eq x
  obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three pg.1 x).1
  obtain ⟨c,hc⟩ := (particle_span w kc two three ph.1 x).1
  obtain ⟨v,jv⟩ := (particle_span w kc two three pj.1 x).1
  obtain ⟨z,ac,_⟩ := am_total w (particle_section_aligned w kc pf.1 fa) c
  obtain ⟨d,gd,_⟩ := am_total w rg v
  obtain ⟨p,bv,_⟩ := am_total w (particle_section_aligned w kc pg.1 gb) v
  have bd := eq x a b c d z fa gb hc ⟨v,jv,gd⟩ ac
  have gz := raq_cross w bv gd bd
  have zero := ad_right w (an_group w) neg am_one_left gz am_zero_left
  exact (expand x x o).mpr ⟨a,b,fa,gb,z,p,⟨c,hc,ac⟩,⟨v,jv,bv⟩,an_swap w zero⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingWeight
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Evaluate the two factors independently before taking the product. -/
def OuterReading (Q : X → X → Prop) (e o : X) (F' H' : X → X → Prop) (x y z : X) : Prop :=
  ∃ a b, F' x a ∧ H' y b ∧ am_mul Q e o a b z


theorem particle_coupling_outer (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (pf : PowerSpace Q e o K e F') (fu : F' u e) (wf : AxisWeight Q e o K L i F')
    (ph : PowerSpace Q e o K r H') :
    Coupling Q e o t K (OuterReading Q e o F' H') ∧
      (∀ y, AxisWeight Q e o K L i (fun x z => OuterReading Q e o F' H' x y z)) ∧
      Equivalent (OuterReading Q e o F' H' u) H' := by
  have right : ∀ x, PowerSpace Q e o K r (OuterReading Q e o F' H' x) := by
    intro x
    obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
    have space := particle_power_space w kc lp r
    refine space.2.2.1 _ _ (space.2.1.1 a _ (particle_section_aligned w kc pf.1 fa) ph) ?_
    intro y z
    constructor
    · rintro ⟨b,hb,ab⟩
      exact ⟨a,b,fa,hb,ab⟩
    rintro ⟨c,b,fc,hb,cb⟩
    exact ⟨b,hb,am_move w cb (particle_section_single w kc two three pf.1 fc fa) am_refl am_refl⟩
  have ratio : ∀ y b, H' y b → SectionRatio Q e o F'
      (fun x z => OuterReading Q e o F' H' x y z) b := by
    rintro y b hb x a z fa ⟨c,d,fc,hd,cd⟩
    exact aq_comm w (am_move w cd (particle_section_single w kc two three pf.1 fc fa)
      (particle_section_single w kc two three ph.1 hd hb) am_refl) (particle_section_aligned w kc ph.1 hb)
  have left : ∀ y, PowerSpace Q e o K e (fun x z => OuterReading Q e o F' H' x y z) := by
    intro y
    obtain ⟨b,hb⟩ := (particle_span w kc two three ph.1 y).1
    have space := particle_power_space w kc lp e
    refine space.2.2.1 _ _ (space.2.1.1 b _ (particle_section_aligned w kc ph.1 hb) pf) ?_
    intro x z
    constructor
    · rintro ⟨a,fa,ba⟩
      exact ⟨a,b,fa,hb,aq_comm w ba (particle_section_aligned w kc pf.1 fa)⟩
    intro prod
    obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
    exact ⟨a,fa,ratio y b hb x a z fa prod⟩
  refine ⟨(select _).mpr ⟨left,right⟩,?_,?_⟩
  · intro y
    obtain ⟨b,hb⟩ := (particle_span w kc two three ph.1 y).1
    exact particle_line_scale w kc two three pf.1 (ratio y b hb) wf
  intro y z
  constructor
  · rintro ⟨a,b,fa,hb,ab⟩
    exact particle_section_rows w kc ph.1 hb (am_congr w am_one_left ab
      (particle_section_single w kc two three pf.1 fu fa) am_refl)
  exact fun hz => ⟨e,z,fu,hz,am_one_left⟩


/-- One fixed primitive weight in the first argument leaves exactly
    the entire quadratic section space on the second. -/
theorem particle_coupling_weight (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x))) :
    ∀ i F' u, PowerSpace Q e o K e F' → F' u e → SectionOrder Q e o K i →
      AxisWeight Q e o K L i F' →
      (∀ H', PowerSpace Q e o K r H' →
        Coupling Q e o t K (OuterReading Q e o F' H') ∧
        (∀ y, AxisWeight Q e o K L i (fun x z => OuterReading Q e o F' H' x y z)) ∧
        Equivalent (OuterReading Q e o F' H' u) H') ∧
      ∀ Φ, Coupling Q e o t K Φ →
        ((∀ y, AxisWeight Q e o K L i (fun x z => Φ x y z)) ↔
          ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o F' H' x)) ∧
            ∀ J', PowerSpace Q e o K r J' →
              (∀ x, Equivalent (Φ x) (OuterReading Q e o F' J' x)) → Equivalent H' J') := by
  intro i F' u pf fu ord wf
  have make := fun H' (ph : PowerSpace Q e o K r H') =>
    particle_coupling_outer w kc lp two three select pf fu wf ph
  refine ⟨make,?_⟩
  intro Φ test
  obtain ⟨left,right⟩ := (select Φ).mp test
  have one : SectionOrder Q e o K e := ⟨F',pf.1,⟨u,e,fu,am_one_live w⟩,pf.2⟩
  constructor
  · intro weight
    refine ⟨Φ u,right u,?_,?_⟩
    · intro x y z
      obtain ⟨l,ratio,_⟩ := particle_line_ratio w kc lp two three four one pf (left y)
        ⟨u,e,fu,am_one_live w⟩ ord wf (weight y)
      have read : ∀ a b c, F' x a → Φ u y b → Φ x y c → am_mul Q e o a b c := by
        intro a b c fa ub xc
        have lb := ratio u e b fu ub
        have same := am_congr w (am_one_right w (ad_axis w lb)) lb am_refl am_refl
        exact aq_comm w (am_move w (ratio x a c fa xc) same am_refl am_refl)
          (particle_section_aligned w kc pf.1 fa)
      constructor
      · intro xz
        obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
        obtain ⟨b,ub⟩ := (particle_span w kc two three (right u).1 y).1
        exact ⟨a,b,fa,ub,read a b z fa ub xz⟩
      rintro ⟨a,b,fa,ub,ab⟩
      obtain ⟨c,xc⟩ := (particle_span w kc two three (right x).1 y).1
      exact particle_section_rows w kc (right x).1 xc (am_congr w (read a b c fa ub xc) ab am_refl am_refl)
    intro J' pj eq y z
    exact (eq u y z).trans ((make J' pj).2.2 y z)
  rintro ⟨H',ph,eq,_⟩ y
  have weight := (make H' ph).2.1 y
  intro R' ck cl fix s phase
  obtain ⟨l,pow,gain⟩ := weight R' ck cl fix s phase
  exact ⟨l,pow,fun x v a b xv xa vb =>
    gain x v a b xv ((eq x y a).mp xa) ((eq v y b).mp vb)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingCompare
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Moving only the second argument must preserve all previously
    observed diagonal equalities if it is to act on the diagonal data. -/
def PreservesDiagonal (Q : X → X → Prop) (e o t : X) (K : X → X → X → Prop)
    (R' : X → X → Prop) : Prop :=
  ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ →
      (∀ x z, Φ x x z ↔ Ψ x x z) → ∀ x y, R' x y → ∀ z, Φ x y z ↔ Ψ x y z


/-- The same product at one input gives equivalent diagonals. -/
theorem particle_coupling_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pf : PowerSpace Q e o K e F') (ph : PowerSpace Q e o K r H')
    (pd : PowerSpace Q e o K t D') (prod : SectionProduct Q e o F' H' D') :
    ∀ x z, OuterReading Q e o F' H' x x z ↔ D' x z := by
  intro x z
  constructor
  · rintro ⟨a,b,fa,hb,ab⟩
    obtain ⟨d,dd⟩ := (particle_span w kc two three pd.1 x).1
    exact particle_section_rows w kc pd.1 dd
      (am_congr w (prod x a b d fa hb dd) ab am_refl am_refl)
  intro dz
  obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨b,hb⟩ := (particle_span w kc two three ph.1 x).1
  exact ⟨a,b,fa,hb,prod x a b z fa hb dz⟩


theorem particle_coupling_compare (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (fx : F' x e) (gx : G' x e)
    (wf : AxisWeight Q e o K L o F') (wg : AxisWeight Q e o K L e G')
    (ph : PowerSpace Q e o K r H') (pj : PowerSpace Q e o K r J')
    (pd : PowerSpace Q e o K t D')
    (fh : SectionProduct Q e o F' H' D') (gj : SectionProduct Q e o G' J' D')
    (respect : PreservesDiagonal Q e o t K R') :
    ∀ x y a b u v z, R' x y → F' x a → G' x b → H' y u → J' y v →
      am_mul Q e o a u z → am_mul Q e o b v z := by
  have one := (particle_coupling_outer w kc lp two three select pf fx wf ph).1
  have two' := (particle_coupling_outer w kc lp two three select pg gx wg pj).1
  have left := particle_coupling_product w kc two three pf ph pd fh
  have right := particle_coupling_product w kc two three pg pj pd gj
  have same := respect _ _ one two' (fun x z => (left x z).trans (right x z).symm)
  intro x y a b u v z xy fa gb hu jv az
  obtain ⟨c,d,gc,jd,cd⟩ := (same x y xy z).mp ⟨a,u,fa,hu,az⟩
  exact am_move w cd (particle_section_single w kc two three pg.1 gc gb)
    (particle_section_single w kc two three pj.1 jd jv) am_refl


/-- A scalar multiplies each second slice by its square and hence
    transports diagonal agreement. -/
theorem particle_coupling_transport (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x))) (eq : Equivalent R' (am_mul Q e o s))
    (ss : am_mul Q e o s s q) :
    PreservesDiagonal Q e o t K R' ∧
      ∀ H', PowerSpace Q e o K r H' → MotionGain Q e o R' H' q := by
  have all : ∀ H', PowerSpace Q e o K r H' → MotionGain Q e o R' H' q :=
    fun _ ph => particle_joint_scalar_gain w kc two three eq ph
      (rpow_succ (rpow_one w (ad_axis w ss)) two ss)
  refine ⟨?_,all⟩
  intro Φ Ψ left right same x y xy z
  have ph := ((select Φ).mp left).2 x
  have pj := ((select Ψ).mp right).2 x
  obtain ⟨a,fa⟩ := (particle_span w kc two three ph.1 x).1
  obtain ⟨b,fb⟩ := (particle_span w kc two three ph.1 y).1
  obtain ⟨c,gc⟩ := (particle_span w kc two three pj.1 y).1
  have ab := all _ ph x y a b xy fa fb
  have ac := all _ pj x y a c xy ((same x a).mp fa) gc
  have bc := am_congr w ab ac am_refl am_refl
  exact ⟨fun fz => particle_section_rows w kc pj.1 gc
    (am_trans (am_rev bc) (particle_section_single w kc two three ph.1 fb fz)),
    fun gz => particle_section_rows w kc ph.1 fb
      (am_trans bc (particle_section_single w kc two three pj.1 gc gz))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingScalar
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Comparing each of the two shared products before and after a
    motion forces preservation of both coordinate lines. The mixed
    product at a common unit input then identifies their two phases. -/
theorem particle_coupling_scalar (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B') (pc : PowerSpace Q e o K r C')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (gg : SectionProduct Q e o G' G' C')
    (fx : F' x e) (gx : G' x e) (ck : TableAction K R')
    (firstEq : ∀ x y a b u v z, R' x y → F' x a → G' x b → B' y u → A' y v →
      am_mul Q e o a u z → am_mul Q e o b v z)
    (secondEq : ∀ x y a b u v z, R' x y → F' x a → G' x b → C' y u → B' y v →
      am_mul Q e o a u z → am_mul Q e o b v z) :
    ∃ s, NormAt Q e o s e ∧ Equivalent R' (am_mul Q e o s) := by
  have frame := particle_primitive_basis w
  have swap : PlaneFrame Q e o e f e :=
    ⟨frame.1,frame.2.2.1,frame.2.1,ap_swap w frame.2.2.2 am_star_zero⟩
  have blankF : ∀ z, R' f z → F' z o := by
    intro z fz
    obtain ⟨u,bu⟩ := (particle_span w kc two three pb.1 z).1
    obtain ⟨v,av⟩ := (particle_span w kc two three pa.1 z).1
    have ev := firstEq f z o e u v o fz ((first f o).mpr swap.2.2.2)
      ((second f e).mpr frame.2.2.1) bu av am_zero_left
    have az := particle_section_rows w kc pa.1 av (am_congr w am_one_left ev am_refl am_refl)
    exact ((particle_orbit_product_zero w kc two three pf.1 pf.1 pa.1 ff z).mp az).elim
      (fun h => h) (fun h => h)
  have blankG : ∀ z, R' e z → G' z o := by
    intro z ez
    obtain ⟨u,cu⟩ := (particle_span w kc two three pc.1 z).1
    obtain ⟨v,bv⟩ := (particle_span w kc two three pb.1 z).1
    have ov := secondEq e z e o u v u ez ((first e e).mpr frame.2.1)
      ((second e o).mpr frame.2.2.2) cu bv am_one_left
    have cz := particle_section_rows w kc pc.1 cu ((am_zero w ov).mpr (.inl am_refl))
    exact ((particle_orbit_product_zero w kc two three pg.1 pg.1 pc.1 gg z).mp cz).elim
      (fun h => h) (fun h => h)
  obtain ⟨a,⟨c,star,unit⟩,fr⟩ := particle_center_axis w kc lp frame first ck blankF
  obtain ⟨b,⟨_,_,other⟩,gr⟩ := particle_center_axis w kc lp swap second ck blankG
  obtain ⟨y,xy⟩ := ck.total x
  obtain ⟨i,fi⟩ := pair.1.1 y
  obtain ⟨j,gj⟩ := pair.2.1.1 y
  have fy := particle_section_rows w kc pf.1 fi
    (am_congr w (fr x y e i xy fx fi) (am_one_right w (ad_axis w unit)) am_refl am_refl)
  have gy := particle_section_rows w kc pg.1 gj
    (am_congr w (gr x y e j xy gx gj) (am_one_right w (ad_axis w other)) am_refl am_refl)
  obtain ⟨u,bu⟩ := (particle_span w kc two three pb.1 y).1
  obtain ⟨v,av⟩ := (particle_span w kc two three pa.1 y).1
  have ev := firstEq x y e e u v u xy fx gx bu av am_one_left
  have vu := am_congr w am_one_left ev am_refl am_refl
  have live : ¬ SameRow Q a o := fun h => am_one_live w ((am_zero w unit).mpr (.inl h))
  have ba := (am_cancel w live (fg y a b u fy gy bu) (ff y a a v fy fy av)).mpr (am_rev vu)
  have central := hs_phase_central w kc lp star unit (R:=am_mul Q e o a) (fun _ _ => Iff.rfl)
  have self : Equivalent (am_mul Q e o a) (am_mul Q e o a) := fun _ _ => Iff.rfl
  have one := rpow_one w (ad_axis w unit)
  exact ⟨a,⟨c,star,unit⟩,particle_factor_unique w kc lp pair ck central.1 fr gr
    (particle_joint_scalar_gain w kc two three self pf one)
    (particle_joint_scalar_gain w kc two three self pg one) am_refl ba⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingRigid
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- If only the second input moves, preservation of all diagonal
    equalities permits precisely the unit scalars. Every quadratic
    then has the same gain. -/
theorem particle_coupling_rigid (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pair : PairResolution Q e o F' G')
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (fx : F' x e) (gx : G' x e)
    (wf : AxisWeight Q e o K L o F') (wg : AxisWeight Q e o K L e G')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B') (pc : PowerSpace Q e o K r C')
    (pu : PowerSpace Q e o K t U') (pv : PowerSpace Q e o K t V')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (gg : SectionProduct Q e o G' G' C') (fb : SectionProduct Q e o F' B' U')
    (fc : SectionProduct Q e o F' C' V') (ga : SectionProduct Q e o G' A' U')
    (gb : SectionProduct Q e o G' B' V') :
    ∀ R', (TableAction K R' ∧ PreservesDiagonal Q e o t K R' ↔
      ∃ s, NormAt Q e o s e ∧ Equivalent R' (am_mul Q e o s)) ∧
      (TableAction K R' → PreservesDiagonal Q e o t K R' →
        ∃ q, ∀ H', PowerSpace Q e o K r H' → MotionGain Q e o R' H' q) := by
  intro R'
  have force : TableAction K R' → PreservesDiagonal Q e o t K R' →
      ∃ s, NormAt Q e o s e ∧ Equivalent R' (am_mul Q e o s) := by
    intro ck respect
    have eq1 := particle_coupling_compare w kc lp two three select pf pg fx gx wf wg pb pa pu fb ga respect
    have eq2 := particle_coupling_compare w kc lp two three select pf pg fx gx wf wg pc pb pv fc gb respect
    exact particle_coupling_scalar w kc lp two three pair first second pf pg pa pb pc
      ff fg gg fx gx ck eq1 eq2
  constructor
  · refine ⟨fun h => force h.1 h.2,?_⟩
    rintro ⟨s,⟨a,star,sa⟩,eq⟩
    obtain ⟨_,ss,_⟩ := am_total w (ad_axis w sa) s
    exact ⟨(hs_phase_central w kc lp star sa eq).1,
      (particle_coupling_transport w kc two three select eq ss).1⟩
  intro ck respect
  obtain ⟨s,⟨_,_,sa⟩,eq⟩ := force ck respect
  obtain ⟨q,ss,_⟩ := am_total w (ad_axis w sa) s
  exact ⟨q,(particle_coupling_transport w kc two three select eq ss).2⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingMotion
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- On the full graph, moving just the second input is always
    possible. Every first weight persists under this operation. -/
theorem particle_coupling_pull (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x))) :
    ∀ R', TableAction K R' → TableAction L R' → ∀ Φ, Coupling Q e o t K Φ →
      ∃ Ψ, Coupling Q e o t K Ψ ∧ (∀ x y v z, R' y v → (Ψ x y z ↔ Φ x v z)) ∧
        ∀ i, (∀ v, AxisWeight Q e o K L i (fun x z => Φ x v z)) →
          ∀ y, AxisWeight Q e o K L i (fun x z => Ψ x y z) := by
  intro R' ck cl Φ test
  obtain ⟨left,right⟩ := (select Φ).mp test
  let Ψ := fun x y z => ∃ v, R' y v ∧ Φ x v z
  have row : ∀ x, PowerSpace Q e o K r (Ψ x) ∧
      ∀ y v z, R' y v → (Ψ x y z ↔ Φ x v z) := by
    intro x
    have space := particle_power_space w kc lp r
    obtain ⟨H',ph,move⟩ := particle_space_pull space ck cl (right x)
    have same : Equivalent H' (Ψ x) := by
      intro y z
      constructor
      · intro hz
        obtain ⟨v,yv⟩ := ck.total y
        exact ⟨v,yv,(move y v z yv).mp hz⟩
      rintro ⟨v,yv,vz⟩
      exact (move y v z yv).mpr vz
    exact ⟨space.2.2.1 _ _ ph same,fun y v z yv => (same y z).symm.trans (move y v z yv)⟩
  refine ⟨Ψ,(select Ψ).mpr ⟨?_,fun x => (row x).1⟩,fun x => (row x).2,?_⟩
  · intro y
    obtain ⟨v,yv⟩ := ck.total y
    exact (particle_power_space w kc lp e).2.2.1 _ _ (left v)
      (fun x z => ((row x).2 y v z yv).symm)
  intro i weight y T' tk tl fix s phase
  obtain ⟨v,yv⟩ := ck.total y
  obtain ⟨h,pow,gain⟩ := weight v T' tk tl fix s phase
  exact ⟨h,pow,fun x u a b xu xa ub => gain x u a b xu
    (((row x).2 y v a yv).mp xa) (((row u).2 y v b yv).mp ub)⟩


theorem particle_coupling_exchange (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (ph : PowerSpace Q e o K r H') (pj : PowerSpace Q e o K r J')
    (ff : SectionProduct Q e o F' F' H') (gg : SectionProduct Q e o G' G' J')
    (swap : ∀ x y, R' x y → ∀ a, F' x a ↔ G' y a) :
    ∀ x y z, R' x y → (H' x z ↔ J' y z) := by
  intro x y z xy
  obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three pg.1 y).1
  have same := particle_section_single w kc two three pg.1 ((swap x y xy a).mp fa) gb
  obtain ⟨u,hu⟩ := (particle_span w kc two three ph.1 x).1
  obtain ⟨v,jv⟩ := (particle_span w kc two three pj.1 y).1
  exact ⟨fun hz => particle_section_rows w kc pj.1 jv (am_rev
    (am_congr w (ff x a a z fa fa hz) (gg y b b v gb gb jv) same same)),
    fun jz => particle_section_rows w kc ph.1 hu
      (am_congr w (ff x a a u fa fa hu) (gg y b b z gb gb jz) same same)⟩


/-- The actual frame exchange interchanges both squares and keeps
    the middle term. Moving the second argument alone by that exchange
    loses diagonal agreement. -/
theorem particle_coupling_swap (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B') (pc : PowerSpace Q e o K r C')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (gg : SectionProduct Q e o G' G' C')
    (rigid : ∀ R', (TableAction K R' ∧ PreservesDiagonal Q e o t K R' ↔
      ∃ s, NormAt Q e o s e ∧ Equivalent R' (am_mul Q e o s)) ∧
      (TableAction K R' → PreservesDiagonal Q e o t K R' →
        ∃ q, ∀ H', PowerSpace Q e o K r H' → MotionGain Q e o R' H' q)) :
    ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e f ∧ R' f e ∧
      ¬ PreservesDiagonal Q e o t K R' ∧
      (∀ x y z, R' x y → (A' x z ↔ C' y z)) ∧
      (∀ x y z, R' x y → (B' x z ↔ B' y z)) ∧
      (∀ x y z, R' x y → (C' x z ↔ A' y z)) := by
  have frame := particle_primitive_basis w
  obtain ⟨_,_,_,_,_,_,_,R',ck,cl,ef,fe,move⟩ := particle_primitive_swap w kc lp frame first second
  refine ⟨R',ck,cl,ef,fe,?_,particle_coupling_exchange w kc two three pf pg pa pc ff gg
    (fun x y xy a => (move x y xy a).1),?_,particle_coupling_exchange w kc two three pg pf pc pa gg ff
    (fun x y xy a => (move x y xy a).2)⟩
  · intro respect
    obtain ⟨s,_,eq⟩ := (rigid R').1.mp ⟨ck,respect⟩
    have se := (eq e f).mp ef
    have blank := ap_linear w frame.2.2.2 se (am_zero_right w (ad_axis w se))
    exact am_one_live w (ap_unique w frame.2.2.1 blank)
  intro x y z xy
  obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three pg.1 x).1
  have ga := (move x y xy a).1.mp fa
  have fb := (move x y xy b).2.mp gb
  obtain ⟨u,bu⟩ := (particle_span w kc two three pb.1 x).1
  obtain ⟨v,bv⟩ := (particle_span w kc two three pb.1 y).1
  have ab : ∀ i j, B' x i → B' y j → SameRow Q i j := fun i j bi bj =>
    am_congr w (fg x a b i fa gb bi)
      (aq_comm w (fg y b a j fb ga bj) (particle_section_aligned w kc pf.1 fa)) am_refl am_refl
  exact ⟨fun bz => particle_section_rows w kc pb.1 bv (am_rev (ab z v bz bv)),
    fun bz => particle_section_rows w kc pb.1 bu (ab u z bu bz)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingFrame
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The mixed factorizations are distinct as tables of two inputs.
    Test them at the first frame vector and the common unit input. -/
theorem particle_coupling_distinct (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (hx : H' x e) (jx : J' x e) :
    OuterReading Q e o F' H' e x e ∧ OuterReading Q e o G' J' e x o ∧
      ¬ OuterReading Q e o G' J' e x e := by
  have base := particle_primitive_basis w
  have fe := (first e e).mpr base.2.1
  have go := (second e o).mpr base.2.2.2
  have pg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
  refine ⟨⟨e,e,fe,hx,am_one_left⟩,⟨o,e,go,jx,am_zero_left⟩,?_⟩
  rintro ⟨a,b,ga,_,ab⟩
  exact am_one_live w ((am_zero w ab).mpr (.inl (particle_section_single w kc two three pg.1 ga go)))


/-- The return test, measured products and two-input classification
    all use the same two primitive readings. -/
theorem particle_coupling_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (mm : am_mul Q e o m m n) (mn : am_mul Q e o m n e)
    (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    ∃ x H' F' G' A' B' C' D' U' V' W' R' S',
          let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
          (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
          hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
          hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
          SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
          SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
          TableAction K R' ∧ TableAction K S' ∧ (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
          TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧
          TraceGain Q e o R' S' V' e ∧ TraceGain Q e o R' S' W' h ∧
          (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
          (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
          (∀ q, CensusGain Q e o K R' S' C' q ↔ SameRow Q q l) ∧
          (∃ Φ, ProductReading Q e o K L Φ ∧
            (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
            (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
          (∀ R', (TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ↔
              Equivalent R' (am_mul Q e o e) ∨ Equivalent R' (am_mul Q e o m) ∨
                Equivalent R' (am_mul Q e o n)) ∧
          (OuterReading Q e o F' B' e x e ∧ OuterReading Q e o G' A' e x o ∧
            ¬ OuterReading Q e o G' A' e x e) ∧
          (OuterReading Q e o F' C' e x e ∧ OuterReading Q e o G' B' e x o ∧
            ¬ OuterReading Q e o G' B' e x e) ∧
          (∀ Φ, Coupling Q e o t K Φ ↔
            (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
            (∀ x, PowerSpace Q e o K r (Φ x))) ∧
          (∀ i F' u, PowerSpace Q e o K e F' → F' u e → SectionOrder Q e o K i →
            AxisWeight Q e o K L i F' →
            (∀ H', PowerSpace Q e o K r H' →
              Coupling Q e o t K (OuterReading Q e o F' H') ∧
              (∀ y, AxisWeight Q e o K L i (fun x z => OuterReading Q e o F' H' x y z)) ∧
              Equivalent (OuterReading Q e o F' H' u) H') ∧
            ∀ Φ, Coupling Q e o t K Φ →
              ((∀ y, AxisWeight Q e o K L i (fun x z => Φ x y z)) ↔
                ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o F' H' x)) ∧
                  ∀ J', PowerSpace Q e o K r J' →
                    (∀ x, Equivalent (Φ x) (OuterReading Q e o F' J' x)) → Equivalent H' J')) ∧
          (∃ x, IntrinsicSum Q e f x ∧ F' x e ∧ G' x e ∧
            ∀ a b c d i j, Aligned Q e a → Aligned Q e b → Aligned Q e c →
              Aligned Q e d → Aligned Q e i → Aligned Q e j →
              ∃ Φ, Coupling Q e o t K Φ ∧ Φ e e a ∧ Φ e f b ∧ Φ e x c ∧
                Φ f e d ∧ Φ f f i ∧ Φ f x j ∧
                ∀ Ψ, Coupling Q e o t K Ψ → Ψ e e a → Ψ e f b → Ψ e x c →
                  Ψ f e d → Ψ f f i → Ψ f x j → ∀ u, Equivalent (Φ u) (Ψ u)) ∧
          (∀ Φ, Coupling Q e o t K Φ →
            PowerSpace Q e o K t (fun x z => Φ x x z) ∧
            (∀ x, Equivalent (Φ x) (CrossEvaluation Q e o F' G' (Φ e) (Φ f) x)) ∧
            ∃ a i j u v d b c, SectionChart Q e o f (Φ e) a i j o ∧
              SectionChart Q e o f (Φ f) u v d o ∧ IntrinsicSum Q i u b ∧ IntrinsicSum Q j v c ∧
              SectionChart Q e o f (fun x z => Φ x x z) a b c d) ∧
          (∀ D', PowerSpace Q e o K t D' ↔
            ∀ i j, Aligned Q e i → Aligned Q e j →
              ∃ Φ, Coupling Q e o t K Φ ∧ Equivalent (fun x z => Φ x x z) D' ∧
                (∃ a, SectionChart Q e o f (Φ e) a i j o) ∧
                ∀ Ψ, Coupling Q e o t K Ψ → Equivalent (fun x z => Ψ x x z) D' →
                  (∃ b, SectionChart Q e o f (Ψ e) b i j o) → ∀ x, Equivalent (Φ x) (Ψ x)) ∧
          (∀ Z', PowerSpace Q e o K e Z' →
            ∃ H' J', PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r J' ∧
              SectionProduct Q e o G' Z' H' ∧ SectionProduct Q e o F' Z' J') ∧
          (∀ R', TableAction K R' → TableAction L R' → ∀ Φ, Coupling Q e o t K Φ →
            ∃ Ψ, Coupling Q e o t K Ψ ∧ (∀ x y v z, R' y v → (Ψ x y z ↔ Φ x v z)) ∧
              ∀ i, (∀ v, AxisWeight Q e o K L i (fun x z => Φ x v z)) →
                ∀ y, AxisWeight Q e o K L i (fun x z => Ψ x y z)) ∧
          (∀ R', (TableAction K R' ∧ PreservesDiagonal Q e o t K R' ↔
            ∃ s, NormAt Q e o s e ∧ Equivalent R' (am_mul Q e o s)) ∧
            (TableAction K R' → PreservesDiagonal Q e o t K R' →
              ∃ q, ∀ H', PowerSpace Q e o K r H' → MotionGain Q e o R' H' q)) ∧
          (∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e f ∧ R' f e ∧
            ¬ PreservesDiagonal Q e o t K R' ∧
            (∀ x y z, R' x y → (A' x z ↔ C' y z)) ∧
            (∀ x y z, R' x y → (B' x z ↔ B' y z)) ∧
            (∀ x y z, R' x y → (C' x z ↔ A' y z))) ∧
          (∀ Φ, Coupling Q e o t K Φ →
            ((∀ x, Φ x x o) ↔
              ∃ Z', PowerSpace Q e o K e Z' ∧ SectionProduct Q e o G' Z' (Φ e) ∧
                SectionProduct Q e o F' Z' (SectionScale Q e o g (Φ f)) ∧
                ∀ W', PowerSpace Q e o K e W' → SectionProduct Q e o G' W' (Φ e) →
                  SectionProduct Q e o F' W' (SectionScale Q e o g (Φ f)) → Equivalent Z' W')) ∧
          ∀ H' J', PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
          ((∀ x a b c d z, F' x a → G' x b → H' x c → J' x d →
            am_mul Q e o a c z → am_mul Q e o b d z) ↔
          ∃ Z', PowerSpace Q e o K e Z' ∧ SectionProduct Q e o G' Z' H' ∧
            SectionProduct Q e o F' Z' J' ∧ ∀ W', PowerSpace Q e o K e W' →
              SectionProduct Q e o G' W' H' → SectionProduct Q e o F' W' J' → Equivalent Z' W') := by
  obtain ⟨x,H',F',G',A',B',C',D',U',V',W',R',S',pair,first,second,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,ck,dk,back,td,tu,tv,tw,sq,mix,other,read,actions⟩ :=
    particle_coupling_basis w kc lp two three four neg opp ph tp tl rl gap roots
  have select := particle_coupling_select w kc two three mm mn me ne diff actions
  have rigid := particle_coupling_rigid w kc lp two three select first second pair hf.1 hg.1 hf.2.2 hg.2.2
    hf.2.1 hg.2.1 ha.1 hb.1 hc.1 hu.1 hv.1 ff fg gg fb fc ga gb
  refine ⟨x,H',F',G',A',B',C',D',U',V',W',R',S',pair,first,second,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,ck,dk,back,td,tu,tv,tw,sq,mix,other,read,actions,
    particle_coupling_distinct w kc two three first second hb.2.2 ha.2.2,
    particle_coupling_distinct w kc two three first second hc.2.2 hb.2.2,
    select,particle_coupling_weight w kc lp two three four select,
    particle_coupling_six w kc lp two three select first second,?_,
    particle_coupling_lift w kc lp two three four select first second,?_,
    particle_coupling_pull w kc lp select,rigid,
    particle_coupling_swap w kc lp two three first second hf.1 hg.1 ha.1 hb.1 hc.1 ff fg gg rigid,
    particle_coupling_hidden w kc lp two three select first second neg,
    fun _ _ ph pj => particle_coupling_overlap w kc two three first second ph pj⟩
  · intro Φ test
    obtain ⟨pd,coefs⟩ := particle_coupling_diagonal w kc lp two three select first second test
    exact ⟨pd,particle_coupling_expand w kc lp two three select first second test,coefs⟩
  intro Z' pz
  obtain ⟨I',pi,gi⟩ := particle_product_make w kc two three hg.1 pz
  obtain ⟨J',pj,fj⟩ := particle_product_make w kc two three hf.1 pz
  exact ⟨I',J',pi,pj,gi,fj⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCouplingReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Classify the two-input graphs surviving simultaneous return,
    their freedom at a fixed first weight, and their diagonal restrictions. -/
theorem particle_coupling_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=

      ∃ f r t k g h l p, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t l g ∧ am_mul Q e o t p r ∧ IntrinsicSum Q e l p ∧
      ¬ SameRow Q p l ∧ (∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a l ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b l) ∧
      PlaneFrame Q e o e e f ∧
      SharedAtom Q e o K L (PowerSpace Q e o K e) ∧ SharedAtom Q e o K L (PowerSpace Q e o K r) ∧
      (∀ a b, Aligned Q e a → Aligned Q e b →
        ∃ F', PowerSpace Q e o K e F' ∧ F' e a ∧ F' f b ∧
          ∀ G', PowerSpace Q e o K e G' → G' e a → G' f b → Equivalent F' G') ∧
      (∃ x, IntrinsicSum Q e f x ∧ ap_value Q e o x e e ∧ ap_value Q e o x f e ∧
        ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
          ∃ F', PowerSpace Q e o K r F' ∧ F' e a ∧ F' f b ∧ F' x c ∧
            ∀ G', PowerSpace Q e o K r G' → G' e a → G' f b → G' x c → Equivalent F' G') ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        (∃ z, IntrinsicSum Q b z a ∧ NormAt Q e o z t ∧
          ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L z I F R) ∧
        ∃ m n, am_mul Q e o a a m ∧ am_mul Q e o b b n ∧
        ¬ SameRow Q m e ∧ ¬ SameRow Q n e ∧ ¬ SameRow Q m n ∧
        am_mul Q e o m m n ∧ am_mul Q e o n n m ∧ am_mul Q e o m n e ∧
        (∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n) ∧
        (∀ H', SectionSpan Q e o (fun _ => True) K H' →
          (MotionGain Q e o (am_mul Q e o m) H' m ↔ PowerSpace Q e o K e H')) ∧
        (∀ H', SectionSpan Q e o (fun _ => True) K H' →
          (MotionGain Q e o (am_mul Q e o m) H' n ↔ PowerSpace Q e o K r H')) ∧
        ∃ x H' F' G' A' B' C' D' U' V' W' R' S',
          let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
          (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
          hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
          hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
          SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
          SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
          TableAction K R' ∧ TableAction K S' ∧ (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
          TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧
          TraceGain Q e o R' S' V' e ∧ TraceGain Q e o R' S' W' h ∧
          (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
          (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
          (∀ q, CensusGain Q e o K R' S' C' q ↔ SameRow Q q l) ∧
          (∃ Φ, ProductReading Q e o K L Φ ∧
            (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
            (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
          (∀ R', (TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ↔
              Equivalent R' (am_mul Q e o e) ∨ Equivalent R' (am_mul Q e o m) ∨
                Equivalent R' (am_mul Q e o n)) ∧
          (OuterReading Q e o F' B' e x e ∧ OuterReading Q e o G' A' e x o ∧
            ¬ OuterReading Q e o G' A' e x e) ∧
          (OuterReading Q e o F' C' e x e ∧ OuterReading Q e o G' B' e x o ∧
            ¬ OuterReading Q e o G' B' e x e) ∧
          (∀ Φ, Coupling Q e o t K Φ ↔
            (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
            (∀ x, PowerSpace Q e o K r (Φ x))) ∧
          (∀ i F' u, PowerSpace Q e o K e F' → F' u e → SectionOrder Q e o K i →
            AxisWeight Q e o K L i F' →
            (∀ H', PowerSpace Q e o K r H' →
              Coupling Q e o t K (OuterReading Q e o F' H') ∧
              (∀ y, AxisWeight Q e o K L i (fun x z => OuterReading Q e o F' H' x y z)) ∧
              Equivalent (OuterReading Q e o F' H' u) H') ∧
            ∀ Φ, Coupling Q e o t K Φ →
              ((∀ y, AxisWeight Q e o K L i (fun x z => Φ x y z)) ↔
                ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o F' H' x)) ∧
                  ∀ J', PowerSpace Q e o K r J' →
                    (∀ x, Equivalent (Φ x) (OuterReading Q e o F' J' x)) → Equivalent H' J')) ∧
          (∃ x, IntrinsicSum Q e f x ∧ F' x e ∧ G' x e ∧
            ∀ a b c d i j, Aligned Q e a → Aligned Q e b → Aligned Q e c →
              Aligned Q e d → Aligned Q e i → Aligned Q e j →
              ∃ Φ, Coupling Q e o t K Φ ∧ Φ e e a ∧ Φ e f b ∧ Φ e x c ∧
                Φ f e d ∧ Φ f f i ∧ Φ f x j ∧
                ∀ Ψ, Coupling Q e o t K Ψ → Ψ e e a → Ψ e f b → Ψ e x c →
                  Ψ f e d → Ψ f f i → Ψ f x j → ∀ u, Equivalent (Φ u) (Ψ u)) ∧
          (∀ Φ, Coupling Q e o t K Φ →
            PowerSpace Q e o K t (fun x z => Φ x x z) ∧
            (∀ x, Equivalent (Φ x) (CrossEvaluation Q e o F' G' (Φ e) (Φ f) x)) ∧
            ∃ a i j u v d b c, SectionChart Q e o f (Φ e) a i j o ∧
              SectionChart Q e o f (Φ f) u v d o ∧ IntrinsicSum Q i u b ∧ IntrinsicSum Q j v c ∧
              SectionChart Q e o f (fun x z => Φ x x z) a b c d) ∧
          (∀ D', PowerSpace Q e o K t D' ↔
            ∀ i j, Aligned Q e i → Aligned Q e j →
              ∃ Φ, Coupling Q e o t K Φ ∧ Equivalent (fun x z => Φ x x z) D' ∧
                (∃ a, SectionChart Q e o f (Φ e) a i j o) ∧
                ∀ Ψ, Coupling Q e o t K Ψ → Equivalent (fun x z => Ψ x x z) D' →
                  (∃ b, SectionChart Q e o f (Ψ e) b i j o) → ∀ x, Equivalent (Φ x) (Ψ x)) ∧
          (∀ Z', PowerSpace Q e o K e Z' →
            ∃ H' J', PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r J' ∧
              SectionProduct Q e o G' Z' H' ∧ SectionProduct Q e o F' Z' J') ∧
          (∀ R', TableAction K R' → TableAction L R' → ∀ Φ, Coupling Q e o t K Φ →
            ∃ Ψ, Coupling Q e o t K Ψ ∧ (∀ x y v z, R' y v → (Ψ x y z ↔ Φ x v z)) ∧
              ∀ i, (∀ v, AxisWeight Q e o K L i (fun x z => Φ x v z)) →
                ∀ y, AxisWeight Q e o K L i (fun x z => Ψ x y z)) ∧
          (∀ R', (TableAction K R' ∧ PreservesDiagonal Q e o t K R' ↔
            ∃ s, NormAt Q e o s e ∧ Equivalent R' (am_mul Q e o s)) ∧
            (TableAction K R' → PreservesDiagonal Q e o t K R' →
              ∃ q, ∀ H', PowerSpace Q e o K r H' → MotionGain Q e o R' H' q)) ∧
          (∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e f ∧ R' f e ∧
            ¬ PreservesDiagonal Q e o t K R' ∧
            (∀ x y z, R' x y → (A' x z ↔ C' y z)) ∧
            (∀ x y z, R' x y → (B' x z ↔ B' y z)) ∧
            (∀ x y z, R' x y → (C' x z ↔ A' y z))) ∧
          (∀ Φ, Coupling Q e o t K Φ →
            ((∀ x, Φ x x o) ↔
              ∃ Z', PowerSpace Q e o K e Z' ∧ SectionProduct Q e o G' Z' (Φ e) ∧
                SectionProduct Q e o F' Z' (SectionScale Q e o g (Φ f)) ∧
                ∀ W', PowerSpace Q e o K e W' → SectionProduct Q e o G' W' (Φ e) →
                  SectionProduct Q e o F' W' (SectionScale Q e o g (Φ f)) → Equivalent Z' W')) ∧
          ∀ H' J', PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
          ((∀ x a b c d z, F' x a → G' x b → H' x c → J' x d →
            am_mul Q e o a c z → am_mul Q e o b d z) ↔
          ∃ Z', PowerSpace Q e o K e Z' ∧ SectionProduct Q e o G' Z' H' ∧
            SectionProduct Q e o F' Z' J' ∧ ∀ W', PowerSpace Q e o K e W' →
              SectionProduct Q e o G' W' H' → SectionProduct Q e o F' W' J' → Equivalent Z' W')
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨h,opp⟩ := (an_group w).reversible.onto r o
  obtain ⟨d,p,l,td,tp,tl,_,dl,diff,gap,sum,_⟩ := particle_third_balance w two three neg
  have rl := az_diff_axis w (ad_axis w (am_reverse w td)) (ad_axis w (am_zero_left (x:=e))) dl
  obtain ⟨_,lin,quad,_⟩ := particle_four_atoms w kc lp two three four
  refine ⟨f,r,t,k,g,h,l,p,two,three,four,neg,opp,tl,tp,gap,diff,sum,
    particle_composition_obstruction w two diff,particle_primitive_basis w,lin,quad,
    particle_coupling_two w kc two three,particle_coupling_three w kc two three,sixth_pair w,?_⟩
  intro a b ph
  obtain ⟨_,ca,cb,_⟩ := particle_factor_six w ph
  obtain ⟨z,bz,norm,_,graph⟩ := particle_factor_gap w kc lp two three ph
  obtain ⟨m,_,aa,_⟩ := particle_trace_phase w ph neg
  obtain ⟨n,_,bb,_⟩ := particle_trace_phase w (sixth_reverse w ph) neg
  obtain ⟨me,ne,dist,mm,nn,mn,roots⟩ := particle_center_roots w ph aa bb
  exact ⟨ca,cb,⟨z,bz,norm,graph⟩,m,n,aa,bb,me,ne,dist,mm,nn,mn,roots,
    particle_coupling_linear w kc two three mm mn me ne dist,
    particle_coupling_quadratic w kc two three mm mn me ne dist,
    particle_coupling_frame w kc lp two three four neg opp ph tp tl rl gap roots mm mn me ne dist⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAlternatingFactor
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The two exchanged products are the two signed contributions to
    the area of x and y, each multiplied by the same linear reading
    at y. Distribution recovers the whole graph, even at zero area. -/
theorem particle_alternating_factor (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o)
    (test : Coupling Q e o t K Φ) (pz : PowerSpace Q e o K e Z')
    (gz : SectionProduct Q e o G' Z' (Φ e))
    (fz : SectionProduct Q e o F' Z' (SectionScale Q e o g (Φ f))) :
    ∀ x y a b z, wa Q e f o x y a → Z' y b → (Φ x y z ↔ am_mul Q e o a b z) := by
  have expand := particle_coupling_expand w kc lp two three select first second test
  have gg := sign_unit w neg
  have rg := ad_axis w gg
  intro x y a b z area hit
  have rb := particle_section_aligned w kc pz.1 hit
  obtain ⟨u,v,ru,rv,_,vf,sum⟩ := particle_frame_at w x
  obtain ⟨xu,xv⟩ := ap_coordinates w sum vf ru
  obtain ⟨i,yi,_⟩ := ap_total w y e
  obtain ⟨j,yj,_⟩ := ap_total w y f
  obtain ⟨c,ec⟩ := (particle_span w kc two three (test.2.1 e) y).1
  obtain ⟨d,fd⟩ := (particle_span w kc two three (test.2.1 f) y).1
  obtain ⟨_,gd,_⟩ := am_total w rg d
  obtain ⟨n,gi,_⟩ := am_total w rg i
  have jb := gz y j b c ((second y j).mpr yj) hit ec
  have ib := fz y i b _ ((first y i).mpr yi) hit ⟨d,fd,gd⟩
  have bn := raq_cross w gi (aq_comm w ib rb) (particle_trace_undo w gg gd)
  obtain ⟨p,uj,_⟩ := am_total w ru j
  obtain ⟨q,vn,_⟩ := am_total w rv n
  obtain ⟨s,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  have left := wa_scale w (wa_second w yj) (am_one_right w ru) uj
  have right := wa_scale w (wa_flip w (wa_first w yi) ((an_left w neg).mp gi)) vf vn
  have whole := wa_add w left right sum pq
  obtain ⟨l,uc,_⟩ := am_total w ru c
  obtain ⟨k,vd,_⟩ := am_total w rv d
  obtain ⟨m,sb,_⟩ := am_total w (wa_aligned w whole) b
  have lk := ag_distrib w pq (raq_cross w uj (aq_comm w jb rb) uc)
    (raq_cross w vn bn vd) (aq_comm w sb rb)
  have value := (expand x y m).mpr ⟨u,v,(first x u).mpr xu,(second x v).mpr xv,
    l,k,⟨c,ec,uc⟩,⟨d,fd,vd⟩,lk⟩
  have ab := am_move w sb (wa_unique w whole area) am_refl am_refl
  exact ⟨fun out => am_move w ab am_refl am_refl
      (particle_section_single w kc two three (test.2.1 x) value out),
    fun mul => particle_section_rows w kc (test.2.1 x) value (am_congr w ab mul am_refl am_refl)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAlternatingArea
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A table motion carries the frame to a frame. Comparing its first
    column with the area companion of its second gives a unit scalar.
    The same scalar acts on the area of every pair, including dependent pairs. -/
theorem particle_alternating_area (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K R') :
    ∃ d, PlaneDet Q e o f R' d ∧ NormAt Q e o d e ∧
      (∀ c, PlaneDet Q e o f R' c → SameRow Q c d) ∧
      ∀ x y p q a b, R' x p → R' y q → wa Q e f o x y a →
        am_mul Q e o d a b → wa Q e f o p q b := by
  obtain ⟨keep,single,add,mul⟩ := hs_action_linear w kc lp ck
  obtain ⟨u,eu⟩ := ck.total e
  obtain ⟨v,fv⟩ := ck.total f
  have frame := particle_primitive_basis w
  have vv := keep fv fv frame.2.2.1
  have target : PlaneFrame Q e o e v u :=
    ⟨frame.1,vv,keep eu eu frame.2.1,keep fv eu (ap_swap w frame.2.2.2 am_star_zero)⟩
  obtain ⟨j,base,jv,_⟩ := frame_complete w vv frame.1
  obtain ⟨d,unit,dj⟩ := frame_phase w base target
  have uv := wa_scale w jv dj (am_one_right w (ad_axis w dj))
  have det : PlaneDet Q e o f R' d := ⟨u,v,eu,fv,uv⟩
  refine ⟨d,det,unit,?_,?_⟩
  · rintro c ⟨p,q,ep,fq,pq⟩
    exact wa_unique w (wa_compat w pq (single ep eu) (single fq fv) am_refl) uv
  intro x y p q a b xp yq xy da
  refine area_all w det ?_ xy xp yq da
  rintro i j m n s t ⟨h,k,ie,jf,hk⟩ es ft mn
  obtain ⟨l,hl⟩ := ck.total h
  obtain ⟨r,kr⟩ := ck.total k
  exact ⟨l,r,mul es hl ie,mul ft kr jf,add hl kr mn hk⟩


/-- For a motion fixing the unit, its phase on the perpendicular line
    is exactly the determinant measured on the whole frame. -/
theorem particle_alternating_phase (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K R') (fix : R' e e) (phase : AxisPhase Q e o R' s) :
    PlaneDet Q e o f R' s := by
  obtain ⟨v,fv⟩ := ck.total f
  have sf := phase f v (ap_swap w (particle_primitive_basis w).2.2.2 am_star_zero) fv
  obtain ⟨_,_,unit⟩ := ((particle_line_axis w kc lp ck fix s).mp phase).1
  exact ⟨e,v,fix,fv,area_scale_right w (wa_unit w) sf (am_one_right w (ad_axis w unit))⟩


/-- Each nonzero second input admits a first input giving nonzero area. -/
theorem particle_alternating_live (w : rw_marked Q e o f M D₀ P)
    (nonzero : ¬ SameRow Q y o) :
    ∃ x d, wa Q e f o x y d ∧ ¬ SameRow Q d o := by
  obtain ⟨d,yy,_⟩ := ap_total w y y
  have live : ¬ SameRow Q d o := fun h => nonzero ((ah_anisotropic w yy).mp h)
  obtain ⟨x,_,xy,_⟩ := frame_complete w yy live
  exact ⟨x,d,xy,live⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAlternatingLift
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Compare the entire two-input response with area times the reading at
    the second point. No choice of an area inverse at coincident points. -/
def AreaProduct (Q : X → X → Prop) (e o f : X) (Φ : X → X → X → Prop)
    (Z' : X → X → Prop) : Prop :=
  ∀ x y a b z, wa Q e f o x y a → Z' y b → (Φ x y z ↔ am_mul Q e o a b z)


theorem particle_alternating_zero (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pz : PowerSpace Q e o K e Z') (hit : Z' y b) (yo : SameRow Q y o) :
    SameRow Q b o := by
  obtain ⟨v,label⟩ := (particle_primitive_label w kc two three).mp pz
  exact ap_unique w (ap_compat w ((label y b).mp hit) yo am_refl am_refl) (ap_zero w v)


/-- A nonzero second input has a complementary first input. At the
    exceptional input the linear section already vanishes. -/
theorem particle_alternating_injective (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pz : PowerSpace Q e o K e Z') (pw : PowerSpace Q e o K e W')
    (az : AreaProduct Q e o f Φ Z') (aw : AreaProduct Q e o f Φ W') :
    Equivalent Z' W' := by
  intro y b
  have single : ∀ a c, Z' y a → W' y c → SameRow Q a c := by
    intro a c za wc
    rcases ro_cases w y with yo|ny
    · exact am_trans (particle_alternating_zero w kc two three pz za yo)
        (am_rev (particle_alternating_zero w kc two three pw wc yo))
    obtain ⟨x,d,xy,nd⟩ := particle_alternating_live w ny
    obtain ⟨u,da,_⟩ := am_total w (wa_aligned w xy) a
    have dc := (aw x y d c u xy wc).mp ((az x y d a u xy za).mpr da)
    exact (am_cancel w nd da dc).mpr am_refl
  obtain ⟨a,za⟩ := (particle_span w kc two three pz.1 y).1
  obtain ⟨c,wc⟩ := (particle_span w kc two three pw.1 y).1
  exact ⟨fun zb => particle_section_rows w kc pw.1 wc (am_rev (single b c zb wc)),
    fun wb => particle_section_rows w kc pz.1 za (single a b za wb)⟩


/-- Every linear section occurs. The constructed response passes the
    original slice and simultaneous motion tests, even at zero area. -/
theorem particle_alternating_lift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o)
    (pz : PowerSpace Q e o K e Z') :
    ∃ Φ, Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧ AreaProduct Q e o f Φ Z' ∧
      ∀ Ψ, AreaProduct Q e o f Ψ Z' → ∀ x, Equivalent (Φ x) (Ψ x) := by
  have pf := (particle_primitive_label w kc two three).mpr ⟨e,first⟩
  have pg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
  obtain ⟨H',ph,gz⟩ := particle_product_make w kc two three pg pz
  obtain ⟨J',pj,fz⟩ := particle_product_make w kc two three pf pz
  have gg := sign_unit w neg
  have pb := (particle_power_space w kc lp r).2.1.1 g _ (ad_axis w gg) pj
  let Φ := CrossEvaluation Q e o F' G' H' (SectionScale Q e o g J')
  obtain ⟨test,left,right⟩ := particle_coupling_realize w kc lp two three select first second ph pb
  have law : AreaProduct Q e o f Φ Z' := by
    apply particle_alternating_factor w kc lp two three select first second neg test pz
    · exact fun x a b c ga zb pc => gz x a b c ga zb ((left x c).mp pc)
    rintro x a b c fa zb ⟨v,pv,gv⟩
    obtain ⟨i,ji,gi⟩ := (right x v).mp pv
    exact am_move w (fz x a b i fa zb ji) am_refl am_refl (am_assoc w gg gi am_one_left gv)
  refine ⟨Φ,test,?_,law,?_⟩
  · intro x
    obtain ⟨b,zb⟩ := (particle_span w kc two three pz.1 x).1
    exact (law x x o b o (wa_self w x) zb).mpr am_zero_left
  intro Ψ other x y z
  obtain ⟨a,xy⟩ := wa_total w x y
  obtain ⟨b,zb⟩ := (particle_span w kc two three pz.1 y).1
  exact (law x y a b z xy zb).trans (other x y a b z xy zb).symm


theorem particle_alternating_iff (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o)
    (test : Coupling Q e o t K Φ) :
    (∀ x, Φ x x o) ↔ ∃ Z', PowerSpace Q e o K e Z' ∧ AreaProduct Q e o f Φ Z' ∧
      ∀ W', PowerSpace Q e o K e W' → AreaProduct Q e o f Φ W' → Equivalent Z' W' := by
  constructor
  · intro diag
    obtain ⟨Z',pz,gz,fz,_⟩ :=
      (particle_coupling_hidden w kc lp two three select first second neg Φ test).mp diag
    have law := particle_alternating_factor w kc lp two three select first second neg test pz gz fz
    exact ⟨Z',pz,law,fun _ pw => particle_alternating_injective w kc two three pz pw law⟩
  rintro ⟨Z',pz,law,_⟩ x
  obtain ⟨b,zb⟩ := (particle_span w kc two three pz.1 x).1
  exact (law x x o b o (wa_self w x) zb).mpr am_zero_left

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAlternatingGain
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The same motion is applied to both inputs of the response. -/
def JointGain (Q : X → X → Prop) (e o : X) (R' : X → X → Prop)
    (Φ : X → X → X → Prop) (h : X) : Prop :=
  ∀ x y u v a b, R' x u → R' y v → Φ x y a → Φ u v b → am_mul Q e o h a b


/-- Test the joint gain against the perpendicular phase on points. -/
def JointWeight (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i : X) (Φ : X → X → X → Prop) : Prop :=
  ∀ R', TableAction K R' → TableAction L R' → R' e e → ∀ s, AxisPhase Q e o R' s →
    ∃ h, rpow_at Q e o s i h ∧ JointGain Q e o R' Φ h


/-- A simultaneous motion contributes the measured determinant exactly
    once. A nonzero area test recovers the remaining gain. -/
theorem particle_alternating_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pz : PowerSpace Q e o K e Z') (law : AreaProduct Q e o f Φ Z')
    (ck : TableAction K R') (det : PlaneDet Q e o f R' d)
    (rh : Aligned Q e h) (dh : am_mul Q e o d h k) :
    MotionGain Q e o R' Z' h ↔ JointGain Q e o R' Φ k := by
  obtain ⟨c,_,⟨b,_,cb⟩,single,area⟩ := particle_alternating_area w kc lp ck
  have cd := am_rev (single d det)
  have nc : ¬ SameRow Q c o := fun co => am_one_live w (am_congr w cb am_zero_left co am_refl)
  have rk := am_closed w dh rh
  constructor
  · intro gain x y u v i j xu yv xi uj
    obtain ⟨a,xy⟩ := wa_total w x y
    obtain ⟨p,ca,_⟩ := am_total w (ad_axis w cb) a
    have uv := area x y u v a p xu yv xy ca
    obtain ⟨m,ym⟩ := (particle_span w kc two three pz.1 y).1
    obtain ⟨n,vn⟩ := (particle_span w kc two three pz.1 v).1
    have old := (law x y a m i xy ym).mp xi
    have new := (law u v p n j uv vn).mp uj
    obtain ⟨t,ki,_⟩ := am_total w rk i
    have pt := aq_quad w dh old (am_move w ca cd am_refl am_refl) (gain y v m n yv ym vn) ki
    exact am_move w ki am_refl am_refl (am_congr w pt new am_refl am_refl)
  intro gain y v m n yv ym vn
  rcases ro_cases w y with yo|ny
  · have yy := ap_compat w (ap_zero w y) (am_rev yo) am_refl am_refl
    have vo := (ah_anisotropic w ((hs_action_linear w kc lp ck).1 yv yv yy)).mp am_refl
    exact am_move w (am_zero_right w rh) am_refl
      (am_rev (particle_alternating_zero w kc two three pz ym yo))
      (am_rev (particle_alternating_zero w kc two three pz vn vo))
  obtain ⟨x,a,xy,na⟩ := particle_alternating_live w ny
  obtain ⟨u,xu⟩ := ck.total x
  obtain ⟨p,ca,_⟩ := am_total w (ad_axis w cb) a
  have uv := area x y u v a p xu yv xy ca
  obtain ⟨i,ai,_⟩ := am_total w (wa_aligned w xy) m
  obtain ⟨j,pj,_⟩ := am_total w (wa_aligned w uv) n
  have ij := gain x y u v i j xu yv ((law x y a m i xy ym).mpr ai) ((law u v p n j uv vn).mpr pj)
  obtain ⟨s,hm,_⟩ := am_total w rh m
  have ps := aq_quad w dh ai (am_move w ca cd am_refl am_refl) hm ij
  exact am_move w hm am_refl am_refl ((am_cancel w (aq_live w ca nc na) ps pj).mpr am_refl)


/-- Exact correspondence of weights, with no division by a phase. -/
theorem particle_alternating_weight (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pz : PowerSpace Q e o K e Z') (law : AreaProduct Q e o f Φ Z')
    (ci : rc_count Q e o i) (step : IntrinsicSum Q i e j) :
    AxisWeight Q e o K L i Z' ↔ JointWeight Q e o K L j Φ := by
  constructor
  · intro weight R' ck cl fix s phase
    obtain ⟨h,pow,gain⟩ := weight R' ck cl fix s phase
    obtain ⟨_,_,unit⟩ := ((particle_line_axis w kc lp ck fix s).mp phase).1
    obtain ⟨k,sh,_⟩ := am_total w (ad_axis w unit) h
    have det := particle_alternating_phase w kc lp ck fix phase
    exact ⟨k,rpow_succ pow step sh,
      (particle_alternating_gain w kc lp two three pz law ck det (rpow_axis w pow) sh).mp gain⟩
  intro weight R' ck cl fix s phase
  obtain ⟨k,pow,gain⟩ := weight R' ck cl fix s phase
  obtain ⟨_,_,unit⟩ := ((particle_line_axis w kc lp ck fix s).mp phase).1
  have rs := ad_axis w unit
  obtain ⟨h,rh,ph,_⟩ := rpow_total w rs ci
  obtain ⟨t,sh,_⟩ := am_total w rs h
  have sk := am_move w sh am_refl am_refl (rpow_unique w (rpow_succ ph step sh) pow)
  have det := particle_alternating_phase w kc lp ck fix phase
  exact ⟨h,ph,(particle_alternating_gain w kc lp two three pz law ck det rh sk).mpr gain⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAlternatingOrder
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The first slot contributes one copy of the scalar, the second
    its square. This holds even when every diagonal value vanishes. -/
theorem particle_alternating_order (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (_lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (test : Coupling Q e o t K Φ) :
    ∀ s R', NormAt Q e o s e → Equivalent R' (am_mul Q e o s) →
      ∀ h, rpow_at Q e o s t h → JointGain Q e o R' Φ h := by
  obtain ⟨left,right⟩ := (select Φ).mp test
  rintro s R' ⟨_,_,unit⟩ eq h pow x y u v a b xu yv hit out
  have rs := ad_axis w unit
  obtain ⟨p,ss,_⟩ := am_total w rs s
  obtain ⟨_,sp,_⟩ := am_total w rs p
  have one := rpow_one w rs
  have sq := rpow_succ one two ss
  have sh := am_move w sp am_refl am_refl (rpow_unique w (rpow_succ sq three sp) pow)
  obtain ⟨c,mid⟩ := (particle_span w kc two three (right x).1 v).1
  have pa := particle_joint_scalar_gain w kc two three eq (right x) sq y v a c yv hit mid
  have sc := particle_joint_scalar_gain w kc two three eq (left v) one x u c b xu mid out
  exact am_compose w sh pa sc


/-- At one nonzero reading the two proposed gains can be cancelled.
    A quarter turn then separates the admitted orders. -/
theorem particle_alternating_order_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (test : Coupling Q e o t K Φ)
    (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o)
    (order : SectionOrder Q e o K j) :
    (∀ s R', NormAt Q e o s e → Equivalent R' (am_mul Q e o s) →
      ∀ h, rpow_at Q e o s j h → JointGain Q e o R' Φ h) ↔ SameRow Q j t := by
  have actual := particle_alternating_order w kc lp two three select test
  constructor
  · intro trial
    obtain ⟨x,y,z,hit,nz⟩ := live
    obtain ⟨i,turn⟩ := turn_exists w
    have ri := turn_axis w turn
    obtain ⟨_,p,_,_,star,_,_,_,cube,_⟩ := particle_phase_values w two three turn
    have unit : NormAt Q e o i e := ⟨p,star,(turn_star w turn star).2⟩
    have third : SectionOrder Q e o K t :=
      (particle_spectrum w kc two three).mpr (.inr (.inr (.inr am_refl)))
    obtain ⟨_,four⟩ := (an_group w).reversible.toProbeSum.total t e
    have count := ((particle_order_range w kc two three four).mp order).1
    obtain ⟨q,_,pow,_⟩ := rpow_total w ri count
    obtain ⟨u,ix,_⟩ := am_total w ri x
    obtain ⟨v,iy,_⟩ := am_total w ri y
    obtain ⟨b,out⟩ := (particle_span w kc two three (test.2.1 u) v).1
    have self : Equivalent (am_mul Q e o i) (am_mul Q e o i) := fun _ _ => Iff.rfl
    have qz := trial i _ unit self q pow x y u v z b ix iy hit out
    have pz := actual i _ unit self p cube x y u v z b ix iy hit out
    exact (particle_phase_distinct w kc two three turn order third pow cube).mp
      (particle_action_cancel w nz qz pz)
  intro jt s R' unit eq h pow
  exact actual s R' unit eq h (rpow_move w pow am_refl jt am_refl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAlternatingMix
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- At the ordered frame the area and the second reading both pick
    up the quarter turn. Removing the area gain would force the same
    turn on the linear reading at the fixed unit, where it reads one. -/
theorem particle_alternating_mix (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pz : PowerSpace Q e o K e Z') (law : AreaProduct Q e o f Φ Z')
    (ze : Z' e e) (zf : Z' f e) (turn : Turn Q e o s)
    (ck : TableAction K R') (cl : TableAction L R') (fix : R' e e)
    (phase : AxisPhase Q e o R' s) : ¬ ∃ h, JointGain Q e o R' Φ h := by
  rintro ⟨h,gain⟩
  obtain ⟨n,neg,ss⟩ := turn
  have rs := ad_axis w ss
  obtain ⟨v,fv⟩ := cl.total f
  have sf := phase f v (ap_swap w (particle_primitive_basis w).2.2.2 am_star_zero) fv
  have ev := area_scale_right w (wa_unit w) sf (am_one_right w rs)
  obtain ⟨u,su,vu⟩ := particle_power_gain w pz.2 (rpow_one w rs) f v e sf zf
  have vs := particle_section_rows w kc pz.1 vu (am_congr w su (am_one_right w rs) am_refl am_refl)
  have old := (law e f e e e (wa_unit w) zf).mpr am_one_left
  have new := (law e v s s n ev vs).mpr ss
  have he := gain e f e v e n fix fv old new
  have hn := am_congr w (am_one_right w (ad_axis w he)) he am_refl am_refl
  have joint : JointGain Q e o R' Φ n := fun x y i j a b xi yj xa ib =>
    am_move w (gain x y i j a b xi yj xa ib) hn am_refl am_refl
  have det := particle_alternating_phase w kc lp ck fix phase
  have single := (particle_alternating_gain w kc lp two three pz law ck det rs ss).mpr joint
  have se := am_congr w (am_one_right w rs) (single e e e e fix ze ze) am_refl am_refl
  exact an_distinct w neg (am_congr w am_one_left ss (am_rev se) (am_rev se))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAlternatingDetect
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

theorem particle_alternating_hit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pz : PowerSpace Q e o K e Z') (law : AreaProduct Q e o f Φ Z') :
    (∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) ↔ ∃ y b, Z' y b ∧ ¬ SameRow Q b o := by
  constructor
  · rintro ⟨x,y,z,pz',nz⟩
    obtain ⟨a,xy⟩ := wa_total w x y
    obtain ⟨b,zb⟩ := (particle_span w kc two three pz.1 y).1
    have az := (law x y a b z xy zb).mp pz'
    exact ⟨y,b,zb,fun bo => nz (am_congr w az (am_zero_right w (ad_axis w az)) am_refl bo)⟩
  rintro ⟨y,b,zb,nb⟩
  have ny := fun yo => nb (particle_alternating_zero w kc two three pz zb yo)
  obtain ⟨x,a,xy,na⟩ := particle_alternating_live w ny
  obtain ⟨z,az,_⟩ := am_total w (wa_aligned w xy) b
  exact ⟨x,y,z,(law x y a b z xy zb).mpr az,aq_live w az na nb⟩


/-- One actual quarter turn detects whether the response has a weight
    under every motion fixing the unit. Its two possibilities come from
    the projection reports for order one. -/
theorem particle_alternating_detect (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (pz : PowerSpace Q e o K e Z') (law : AreaProduct Q e o f Φ Z')
    (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o)
    (turn : Turn Q e o s) (ck : TableAction K R') (cl : TableAction L R')
    (fix : R' e e) (phase : AxisPhase Q e o R' s) :
    (∃ h, JointGain Q e o R' Φ h) ↔
      JointWeight Q e o K L e Φ ∨ JointWeight Q e o K L r Φ := by
  constructor
  · rintro ⟨h,gain⟩
    have nz := (particle_alternating_hit w kc two three pz law).mp live
    obtain ⟨a,za⟩ := (particle_span w kc two three pz.1 e).1
    have diag := (law e e o a o (wa_self w e) za).mpr am_zero_left
    have rh := ad_axis w (gain e e e e o o fix fix diag diag)
    obtain ⟨d,_,sd⟩ := ((particle_line_axis w kc lp ck fix s).mp phase).1
    obtain ⟨c,dh,_⟩ := am_total w (ad_axis w (am_reverse w sd)) h
    have sc := particle_reassociate w sd dh am_one_left
    have det := particle_alternating_phase w kc lp ck fix phase
    have act := (particle_alternating_gain w kc lp two three pz law ck det (am_closed w dh rh) sc).mpr gain
    have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
    obtain ⟨i,ci,rep,_,weight⟩ := particle_line_detect w kc lp two three four one pz nz ck cl fix turn phase act
    have cases : SameRow Q i o ∨ SameRow Q i e := by
      rcases (particle_line_domain w kc two three four e i).mp ⟨one,ci,rep⟩ with h|h|h|h
      · exact (am_one_live w h.1).elim
      · exact h.2
      · exact (ro_strict w (roc_next w two) h.1).elim
      exact (ro_strict w (ro_trans w (roc_next w two) (roc_next w three)) h.1).elim
    have move : ∀ j, SameRow Q i j → AxisWeight Q e o K L j Z' := by
      intro j ij T' tk tl te p tp
      obtain ⟨b,pow,gb⟩ := weight T' tk tl te p tp
      exact ⟨b,rpow_move w pow am_refl ij am_refl,gb⟩
    rcases cases with io|ie
    · have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      exact .inl ((particle_alternating_weight w kc lp two three pz law (rc_null am_refl) oe).mp (move o io))
    exact .inr ((particle_alternating_weight w kc lp two three pz law (count_one w) two).mp (move e ie))
  rintro (low|high)
  · obtain ⟨h,_,gain⟩ := low R' ck cl fix s phase
    exact ⟨h,gain⟩
  obtain ⟨h,_,gain⟩ := high R' ck cl fix s phase
  exact ⟨h,gain⟩


/-- The quarter turn separates every pair of attained exponents. -/
theorem particle_alternating_single (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (test : Coupling Q e o t K Φ) (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o)
    (oi : SectionOrder Q e o K i) (oj : SectionOrder Q e o K j)
    (wi : JointWeight Q e o K L i Φ) (wj : JointWeight Q e o K L j Φ) : SameRow Q i j := by
  obtain ⟨x,y,a,xa,na⟩ := live
  obtain ⟨s,turn⟩ := turn_exists w
  obtain ⟨R',ck,cl,fix,phase⟩ := particle_line_quarter w kc lp turn
  obtain ⟨u,xu⟩ := ck.total x
  obtain ⟨v,yv⟩ := ck.total y
  obtain ⟨b,ub⟩ := (particle_span w kc two three (test.2.1 u) v).1
  obtain ⟨c,pc,gc⟩ := wi R' ck cl fix s phase
  obtain ⟨d,pd,gd⟩ := wj R' ck cl fix s phase
  exact (particle_phase_distinct w kc two three turn oi oj pc pd).mp
    (particle_action_cancel w na (gc x y u v a b xu yv xa ub) (gd x y u v a b xu yv xa ub))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAlternatingRatio
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- For each lifted weight the whole response is unique up to one
    scalar. The ratio is measured on the full table. -/
theorem particle_alternating_ratio (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (pz : PowerSpace Q e o K e Z') (law : AreaProduct Q e o f Φ Z')
    (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o)
    (pw : PowerSpace Q e o K e W') (other : AreaProduct Q e o f Ψ W')
    (oi : SectionOrder Q e o K i) (ci : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (wi : JointWeight Q e o K L j Φ) (wj : JointWeight Q e o K L j Ψ) :
    ∃ d, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o d a b) ∧
      ∀ c, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o c a b) → SameRow Q c d := by
  have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  have nz := (particle_alternating_hit w kc two three pz law).mp live
  have wz := (particle_alternating_weight w kc lp two three pz law ci ij).mpr wi
  have ww := (particle_alternating_weight w kc lp two three pw other ci ij).mpr wj
  obtain ⟨d,ratio,_⟩ := particle_line_ratio w kc lp two three four one pz pw nz oi wz ww
  have all : ∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o d a b := by
    intro x y a b xa xb
    obtain ⟨l,xy⟩ := wa_total w x y
    obtain ⟨m,zm⟩ := (particle_span w kc two three pz.1 y).1
    obtain ⟨n,wn⟩ := (particle_span w kc two three pw.1 y).1
    exact raq_cross w ((law x y l m a xy zm).mp xa) (ratio y m n zm wn)
      ((other x y l n b xy wn).mp xb)
  refine ⟨d,all,?_⟩
  intro c alt
  obtain ⟨x,y,a,xa,na⟩ := live
  obtain ⟨m,wm⟩ := (particle_span w kc two three pw.1 y).1
  obtain ⟨l,xy⟩ := wa_total w x y
  obtain ⟨b,lm,_⟩ := am_total w (wa_aligned w xy) m
  have xb := (other x y l m b xy wm).mpr lm
  exact particle_action_cancel w na (alt x y a b xa xb) (all x y a b xa xb)


/-- No further value of the joint weight occurs in the inherited
    order spectrum. No weight is attributed to an arbitrary mixture. -/
theorem particle_alternating_indices (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (pz : PowerSpace Q e o K e Z') (law : AreaProduct Q e o f Φ Z')
    (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o)
    (test : Coupling Q e o t K Φ) (oi : SectionOrder Q e o K i) :
    JointWeight Q e o K L i Φ ↔
      (SameRow Q i e ∧ JointWeight Q e o K L e Φ) ∨
      (SameRow Q i r ∧ JointWeight Q e o K L r Φ) := by
  constructor
  · intro wi
    obtain ⟨s,turn⟩ := turn_exists w
    obtain ⟨R',ck,cl,fix,phase⟩ := particle_line_quarter w kc lp turn
    obtain ⟨h,_,gain⟩ := wi R' ck cl fix s phase
    have detect := particle_alternating_detect w kc lp two three four pz law live turn ck cl fix phase
    rcases detect.mp ⟨h,gain⟩ with lo|hi
    · have oe : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
      exact .inl ⟨particle_alternating_single w kc lp two three test live oi oe wi lo,lo⟩
    have or' : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))
    exact .inr ⟨particle_alternating_single w kc lp two three test live oi or' wi hi,hi⟩
  rintro (⟨ie,lo⟩|⟨ir,hi⟩) R' ck cl fix s phase
  · obtain ⟨h,pow,gain⟩ := lo R' ck cl fix s phase
    exact ⟨h,rpow_move w pow am_refl (am_rev ie) am_refl,gain⟩
  obtain ⟨h,pow,gain⟩ := hi R' ck cl fix s phase
  exact ⟨h,rpow_move w pow am_refl (am_rev ir) am_refl,gain⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAlternatingPair
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Two distinct lines and a live mixture. The universal scalar
    conclusions range over all couplings with a blank diagonal. -/
theorem particle_alternating_pair (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o)
    (hf : PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e)
    (hg : PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) :
    let live := fun Φ : X → X → X → Prop => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
      let line := fun i Φ Z' => Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧
        AreaProduct Q e o f Φ Z' ∧ live Φ ∧ JointWeight Q e o K L i Φ ∧
        ∀ Ψ, Coupling Q e o t K Ψ → (∀ x, Ψ x x o) → JointWeight Q e o K L i Ψ →
          ∃ d, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o d a b) ∧
            ∀ c, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o c a b) → SameRow Q c d
      (∃ Φ Ψ, line e Φ F' ∧ line r Ψ G' ∧ ¬ JointWeight Q e o K L r Φ ∧
        ¬ JointWeight Q e o K L e Ψ) ∧
      (∃ Φ, Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧ live Φ ∧
        ∀ s R', Turn Q e o s → TableAction K R' → TableAction L R' →
          R' e e → AxisPhase Q e o R' s → ¬ ∃ h, JointGain Q e o R' Φ h) := by
  intro live line
  have zero : SectionOrder Q e o K o := (particle_spectrum w kc two three).mpr (.inl am_refl)
  have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  have pair : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))
  have build : ∀ i j Z', SectionOrder Q e o K i → rc_count Q e o i → IntrinsicSum Q i e j →
      (PowerSpace Q e o K e Z' ∧ AxisWeight Q e o K L i Z' ∧ Z' x e) → ∃ Φ, line j Φ Z' := by
    rintro i j Z' oi ci step ⟨pz,wz,ze⟩
    obtain ⟨Φ,test,diag,law,_⟩ := particle_alternating_lift w kc lp two three select first second neg pz
    have gain := (particle_alternating_weight w kc lp two three pz law ci step).mp wz
    have nz := (particle_alternating_hit w kc two three pz law).mpr ⟨x,e,ze,am_one_live w⟩
    refine ⟨Φ,test,diag,law,nz,gain,?_⟩
    intro Ψ alt blank weight
    obtain ⟨W',pw,other,_⟩ :=
      (particle_alternating_iff w kc lp two three select first second neg alt).mp blank
    exact particle_alternating_ratio w kc lp two three four pz law nz pw other oi ci step gain weight
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  obtain ⟨Φ,lo⟩ := build o e F' zero (rc_null am_refl) oe hf
  obtain ⟨Ψ,hi⟩ := build e r G' one (count_one w) two hg
  have diff : ∀ Φ, Coupling Q e o t K Φ → live Φ →
      JointWeight Q e o K L e Φ → JointWeight Q e o K L r Φ → False :=
    fun _ test nz a b => ro_strict w (roc_next w two)
      (particle_alternating_single w kc lp two three test nz one pair a b)
  refine ⟨⟨Φ,Ψ,lo,hi,diff Φ lo.1 lo.2.2.2.1 lo.2.2.2.2.1,
    fun other => diff Ψ hi.1 hi.2.2.2.1 other hi.2.2.2.2.1⟩,?_⟩
  obtain ⟨Z',pz,ze,zf,_⟩ := particle_coupling_two w kc two three e e am_unit am_unit
  obtain ⟨Θ,test,diag,law,_⟩ := particle_alternating_lift w kc lp two three select first second neg pz
  have nz := (particle_alternating_hit w kc two three pz law).mpr ⟨e,e,ze,am_one_live w⟩
  exact ⟨Θ,test,diag,nz,fun _ _ => particle_alternating_mix w kc lp two three pz law ze zf⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAlternatingSwap
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Compare exchange at (y,x) and (y,−x). The original readings
    agree by the quadratic response. The exchanged readings are
    opposites by the linear response. No cancellation of the
    proposed exchange multiplier is needed. -/
theorem particle_alternating_swap (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (test : Coupling Q e o t K Φ)
    (swap : ∀ x y a b, Φ x y a → Φ y x b → am_mul Q e o s a b) :
    ∀ x y, Φ x y o := by
  obtain ⟨left,right⟩ := (select Φ).mp test
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  have gg := sign_unit w neg
  have one := rpow_one w (ad_axis w gg)
  have square := rpow_succ one two gg
  intro x y
  obtain ⟨a,xa⟩ := (particle_span w kc two three (right x).1 y).1
  obtain ⟨b,yb⟩ := (particle_span w kc two three (right y).1 x).1
  obtain ⟨u,gx,_⟩ := am_total w (ad_axis w gg) x
  obtain ⟨c,ga,uc⟩ := particle_power_gain w (left y).2 one x u a gx xa
  obtain ⟨d,eb,yd⟩ := particle_power_gain w (right y).2 square x u b gx yb
  have bd := am_congr w am_one_left eb am_refl am_refl
  have ac := am_congr w (swap y x b a yb xa) (swap y u d c yd uc) am_refl bd
  exact particle_section_rows w kc (right x).1 xa ((an_fixed w ((an_left w neg).mp ga)).mp ac)


/-- On the zero coupling every scalar works, and having any exchange
    law already puts its multiplier on the scalar axis. -/
theorem particle_alternating_swap_iff (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (test : Coupling Q e o t K Φ) :
    (∀ x y a b, Φ x y a → Φ y x b → am_mul Q e o s a b) ↔
      Aligned Q e s ∧ ∀ x y, Φ x y o := by
  constructor
  · intro swap
    have zero := particle_alternating_swap w kc two three select test swap
    exact ⟨ad_axis w (swap o o o o (zero o o) (zero o o)),zero⟩
  rintro ⟨axis,zero⟩ x y a b xa yb
  exact am_move w (am_zero_right w axis) am_refl
    (particle_section_single w kc two three (test.2.1 x) (zero x y) xa)
    (particle_section_single w kc two three (test.2.1 y) (zero y x) yb)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAlternatingClass
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Test every linear lift, arbitrary table motion, and every accepted
    response. The live and mixed witnesses are constructed together. -/
theorem particle_alternating_class (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o)
    (hf : PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e)
    (hg : PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) :
    (∀ Z', PowerSpace Q e o K e Z' → ∃ Φ, Coupling Q e o t K Φ ∧
        (∀ x, Φ x x o) ∧ AreaProduct Q e o f Φ Z' ∧
        ∀ Ψ, AreaProduct Q e o f Ψ Z' → ∀ x, Equivalent (Φ x) (Ψ x)) ∧
      (∀ R', TableAction K R' → ∃ d, PlaneDet Q e o f R' d ∧ NormAt Q e o d e ∧
        (∀ c, PlaneDet Q e o f R' c → SameRow Q c d) ∧
        ∀ x y u v a b, R' x u → R' y v → wa Q e f o x y a →
          am_mul Q e o d a b → wa Q e f o u v b) ∧
      (∃ s, Turn Q e o s) ∧
      (∀ s, Turn Q e o s → ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e e ∧ AxisPhase Q e o R' s) ∧
      (∀ Φ, Coupling Q e o t K Φ →
        ((∀ x, Φ x x o) ↔ ∃ Z', PowerSpace Q e o K e Z' ∧ AreaProduct Q e o f Φ Z' ∧
          ∀ W', PowerSpace Q e o K e W' → AreaProduct Q e o f Φ W' → Equivalent Z' W') ∧
        (∀ s, (∀ x y a b, Φ x y a → Φ y x b → am_mul Q e o s a b) ↔
          Aligned Q e s ∧ ∀ x y, Φ x y o) ∧
        (∀ s R', NormAt Q e o s e → Equivalent R' (am_mul Q e o s) →
          ∀ h, rpow_at Q e o s t h → JointGain Q e o R' Φ h) ∧
        ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) → ∀ j, SectionOrder Q e o K j →
          ((∀ s R', NormAt Q e o s e → Equivalent R' (am_mul Q e o s) →
            ∀ h, rpow_at Q e o s j h → JointGain Q e o R' Φ h) ↔ SameRow Q j t)) ∧
        ∀ Z', PowerSpace Q e o K e Z' → AreaProduct Q e o f Φ Z' →
          (∀ R' d h k, TableAction K R' → PlaneDet Q e o f R' d →
            Aligned Q e h → am_mul Q e o d h k →
            (MotionGain Q e o R' Z' h ↔ JointGain Q e o R' Φ k)) ∧
          (∀ i j, rc_count Q e o i → IntrinsicSum Q i e j →
            (AxisWeight Q e o K L i Z' ↔ JointWeight Q e o K L j Φ)) ∧
          ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) ↔ ∃ y b, Z' y b ∧ ¬ SameRow Q b o) ∧
          ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
            (∀ s R', Turn Q e o s → TableAction K R' → TableAction L R' → R' e e →
              AxisPhase Q e o R' s → ((∃ h, JointGain Q e o R' Φ h) ↔
                JointWeight Q e o K L e Φ ∨ JointWeight Q e o K L r Φ)) ∧
            ∀ i, SectionOrder Q e o K i → (JointWeight Q e o K L i Φ ↔
              (SameRow Q i e ∧ JointWeight Q e o K L e Φ) ∨
              (SameRow Q i r ∧ JointWeight Q e o K L r Φ)))) ∧
      let live := fun Φ : X → X → X → Prop => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
      let line := fun i Φ Z' => Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧
        AreaProduct Q e o f Φ Z' ∧ live Φ ∧ JointWeight Q e o K L i Φ ∧
        ∀ Ψ, Coupling Q e o t K Ψ → (∀ x, Ψ x x o) → JointWeight Q e o K L i Ψ →
          ∃ d, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o d a b) ∧
            ∀ c, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o c a b) → SameRow Q c d
      (∃ Φ Ψ, line e Φ F' ∧ line r Ψ G' ∧ ¬ JointWeight Q e o K L r Φ ∧
        ¬ JointWeight Q e o K L e Ψ) ∧
      (∃ Φ, Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧ live Φ ∧
        ∀ s R', Turn Q e o s → TableAction K R' → TableAction L R' →
          R' e e → AxisPhase Q e o R' s → ¬ ∃ h, JointGain Q e o R' Φ h) := by
  refine ⟨fun _ => particle_alternating_lift w kc lp two three select first second neg,
    fun _ => particle_alternating_area w kc lp,turn_exists w,
    fun _ => particle_line_quarter w kc lp,?_,
    particle_alternating_pair w kc lp two three four select first second neg hf hg⟩
  intro Φ test
  refine ⟨particle_alternating_iff w kc lp two three select first second neg test,
    fun _ => particle_alternating_swap_iff w kc two three select test,
    particle_alternating_order w kc lp two three select test,
    fun live _ => particle_alternating_order_unique w kc lp two three select test live,?_⟩
  intro Z' pz law
  refine ⟨fun _ _ _ _ => particle_alternating_gain w kc lp two three pz law,
    fun _ _ => particle_alternating_weight w kc lp two three pz law,
    particle_alternating_hit w kc two three pz law,?_⟩
  intro live
  exact ⟨fun _ _ => particle_alternating_detect w kc lp two three four pz law live,
    fun _ => particle_alternating_indices w kc lp two three four pz law live test⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAlternatingCenter
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

theorem particle_alternating_scalar (w : rw_marked Q e o f M D₀ P)
    (eq : Equivalent R' (am_mul Q e o a)) (sq : am_mul Q e o a a b) :
    PlaneDet Q e o f R' b := by
  have ae := am_one_right w (ad_axis w sq)
  obtain ⟨v,av,_⟩ := am_total w (ad_axis w sq) f
  exact ⟨a,v,(eq e a).mpr ae,(eq f v).mpr av,
    area_scale_right w (wa_scale w (wa_unit w) ae ae) av sq⟩


/-- Recover the cubic constraint using only two area responses.
    Neither coupling membership nor invariance of any cubic is used. -/
theorem particle_alternating_force (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G') (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (left : AreaProduct Q e o f Φ F') (right : AreaProduct Q e o f Ψ G')
    (ck : TableAction K R') (fixF : JointGain Q e o R' Φ e) (fixG : JointGain Q e o R' Ψ e) :
    ∃ a, hs_cube Q e o a e ∧ Equivalent R' (am_mul Q e o a) := by
  obtain ⟨d,det,⟨a,star,da⟩,single,_⟩ := particle_alternating_area w kc lp ck
  have ad := am_reverse w da
  have ra := ad_axis w ad
  have fr := (particle_alternating_gain w kc lp two three pf left ck det ra da).mpr fixF
  have gr := (particle_alternating_gain w kc lp two three pg right ck det ra da).mpr fixG
  have self : Equivalent (am_mul Q e o a) (am_mul Q e o a) := fun _ _ => Iff.rfl
  have central := hs_phase_central w kc lp (am_star_rev w star) ad self
  have one := rpow_one w ra
  have eq := particle_factor_unique w kc lp pair ck central.1 fr gr
    (particle_joint_scalar_gain w kc two three self pf one)
    (particle_joint_scalar_gain w kc two three self pg one) am_refl am_refl
  obtain ⟨b,aa,_⟩ := am_total w ra a
  have bd := single b (particle_alternating_scalar w eq aa)
  exact ⟨a,⟨d,am_move w aa am_refl am_refl bd,ad⟩,eq⟩


/-- The common pointwise stabilizer of the two area readings, both
    invisible on the diagonal, agrees with that of all cubic sections. -/
theorem particle_alternating_center (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G') (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (actions : ∀ R', (TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ↔
      Equivalent R' (am_mul Q e o e) ∨ Equivalent R' (am_mul Q e o m) ∨ Equivalent R' (am_mul Q e o n))
    (left : AreaProduct Q e o f Φ F') (right : AreaProduct Q e o f Ψ G') (R' : X → X → Prop) :
    (TableAction K R' ∧ JointGain Q e o R' Φ e ∧ JointGain Q e o R' Ψ e) ↔
      (TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') := by
  constructor
  · rintro ⟨ck,hf,hg⟩
    obtain ⟨a,cube,eq⟩ := particle_alternating_force w kc lp two three pair pf pg left right ck hf hg
    exact ⟨ck,(particle_center_suffices w kc lp two three cube eq).2.2⟩
  intro all
  have ck := all.1
  have useRoot : ∀ a, hs_cube Q e o a e → Equivalent R' (am_mul Q e o a) →
      JointGain Q e o R' Φ e ∧ JointGain Q e o R' Ψ e := by
    rintro a ⟨b,aa,ab⟩ eq
    have ra := ad_axis w aa
    have det := particle_alternating_scalar w eq aa
    have ba := am_reverse w ab
    have one := rpow_one w ra
    exact ⟨(particle_alternating_gain w kc lp two three pf left ck det ra ba).mp
      (particle_joint_scalar_gain w kc two three eq pf one),
      (particle_alternating_gain w kc lp two three pg right ck det ra ba).mp
        (particle_joint_scalar_gain w kc two three eq pg one)⟩
  refine ⟨ck,?_⟩
  rcases (actions R').mp all with eq|eq|eq
  · exact useRoot e ((roots e).mpr (.inl am_refl)) eq
  · exact useRoot m ((roots m).mpr (.inr (.inl am_refl))) eq
  exact useRoot n ((roots n).mpr (.inr (.inr am_refl))) eq

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAlternatingRead
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Evaluate the existing product law at the primitive positions and
    at their two shifted positions. All four readings use one calibration. -/
theorem particle_alternating_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (sq : ∀ z, CensusGain Q e o K R' S' A' z ↔ SameRow Q z l)
    (mix : ∀ z, CensusGain Q e o K R' S' B' z ↔ SameRow Q z p) :
    (∃ Φ, ProductReading Q e o K L Φ ∧
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
        (∀ Φ, ProductReading Q e o K L Φ →
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
          (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
          (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) := by
  obtain ⟨example',unique⟩ := particle_composition_select w kc lp two three four rl gap sq mix
  refine ⟨example',?_⟩
  intro Φ rule low high
  have values := (unique Φ rule).mp ⟨low,high⟩
  have dom := particle_line_domain w kc two three four
  have one : Position Q e o K t e :=
    (dom t e).mpr (.inr (.inr (.inr ⟨am_refl,.inr (.inl am_refl)⟩)))
  have pair : Position Q e o K t r :=
    (dom t r).mpr (.inr (.inr (.inr ⟨am_refl,.inr (.inr (.inl am_refl))⟩)))
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
  have blank := (values t e one o).mpr ((particle_composition_cubic w neg tl rl).mpr oe)
  have unit := (values t r pair e).mpr ((particle_composition_cubic w neg tl rl).mpr two)
  exact ⟨fun z => (low z).trans (sq z),fun z => (high z).trans (mix z),
    fun z => ⟨fun hz => particle_composition_single rule one hz blank,
      fun zo => rule.2.1 _ _ _ _ _ _ am_refl am_refl (am_rev zo) blank⟩,
    fun z => ⟨fun hz => particle_composition_single rule pair hz unit,
      fun ze => rule.2.1 _ _ _ _ _ _ am_refl am_refl (am_rev ze) unit⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAlternatingFrame
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Recover the two unit-probed readings in the very same frame as
    the area tests. No measurement rule enters the response tests. -/
theorem particle_alternating_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (mm : am_mul Q e o m m n) (mn : am_mul Q e o m n e)
    (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    ∃ x F' G' A' B' R' S',
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
      (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
      (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
      TableAction K R' ∧ TableAction K S' ∧ (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
      (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
      (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
      (∃ Φ, ProductReading Q e o K L Φ ∧
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
        (∀ Φ, ProductReading Q e o K L Φ →
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
          (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
          (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
      (∀ Φ Ψ, AreaProduct Q e o f Φ F' → AreaProduct Q e o f Ψ G' →
        ∀ T', (TableAction K T' ∧ JointGain Q e o T' Φ e ∧ JointGain Q e o T' Ψ e) ↔
          (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H')) ∧
      (∀ T', (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H') ↔
        Equivalent T' (am_mul Q e o e) ∨ Equivalent T' (am_mul Q e o m) ∨
          Equivalent T' (am_mul Q e o n)) ∧
      (∀ Φ, Coupling Q e o t K Φ ↔
          (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
          (∀ x, PowerSpace Q e o K r (Φ x))) ∧
      (∀ Z', PowerSpace Q e o K e Z' → ∃ Φ, Coupling Q e o t K Φ ∧
        (∀ x, Φ x x o) ∧ AreaProduct Q e o f Φ Z' ∧
        ∀ Ψ, AreaProduct Q e o f Ψ Z' → ∀ x, Equivalent (Φ x) (Ψ x)) ∧
      (∀ R', TableAction K R' → ∃ d, PlaneDet Q e o f R' d ∧ NormAt Q e o d e ∧
        (∀ c, PlaneDet Q e o f R' c → SameRow Q c d) ∧
        ∀ x y u v a b, R' x u → R' y v → wa Q e f o x y a →
          am_mul Q e o d a b → wa Q e f o u v b) ∧
      (∃ s, Turn Q e o s) ∧
      (∀ s, Turn Q e o s → ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e e ∧ AxisPhase Q e o R' s) ∧
      (∀ Φ, Coupling Q e o t K Φ →
        ((∀ x, Φ x x o) ↔ ∃ Z', PowerSpace Q e o K e Z' ∧ AreaProduct Q e o f Φ Z' ∧
          ∀ W', PowerSpace Q e o K e W' → AreaProduct Q e o f Φ W' → Equivalent Z' W') ∧
        (∀ s, (∀ x y a b, Φ x y a → Φ y x b → am_mul Q e o s a b) ↔
          Aligned Q e s ∧ ∀ x y, Φ x y o) ∧
        (∀ s R', NormAt Q e o s e → Equivalent R' (am_mul Q e o s) →
          ∀ h, rpow_at Q e o s t h → JointGain Q e o R' Φ h) ∧
        ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) → ∀ j, SectionOrder Q e o K j →
          ((∀ s R', NormAt Q e o s e → Equivalent R' (am_mul Q e o s) →
            ∀ h, rpow_at Q e o s j h → JointGain Q e o R' Φ h) ↔ SameRow Q j t)) ∧
        ∀ Z', PowerSpace Q e o K e Z' → AreaProduct Q e o f Φ Z' →
          (∀ R' d h k, TableAction K R' → PlaneDet Q e o f R' d →
            Aligned Q e h → am_mul Q e o d h k →
            (MotionGain Q e o R' Z' h ↔ JointGain Q e o R' Φ k)) ∧
          (∀ i j, rc_count Q e o i → IntrinsicSum Q i e j →
            (AxisWeight Q e o K L i Z' ↔ JointWeight Q e o K L j Φ)) ∧
          ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) ↔ ∃ y b, Z' y b ∧ ¬ SameRow Q b o) ∧
          ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
            (∀ s R', Turn Q e o s → TableAction K R' → TableAction L R' → R' e e →
              AxisPhase Q e o R' s → ((∃ h, JointGain Q e o R' Φ h) ↔
                JointWeight Q e o K L e Φ ∨ JointWeight Q e o K L r Φ)) ∧
            ∀ i, SectionOrder Q e o K i → (JointWeight Q e o K L i Φ ↔
              (SameRow Q i e ∧ JointWeight Q e o K L e Φ) ∨
              (SameRow Q i r ∧ JointWeight Q e o K L r Φ)))) ∧
      let live := fun Φ : X → X → X → Prop => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
      let line := fun i Φ Z' => Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧
        AreaProduct Q e o f Φ Z' ∧ live Φ ∧ JointWeight Q e o K L i Φ ∧
        ∀ Ψ, Coupling Q e o t K Ψ → (∀ x, Ψ x x o) → JointWeight Q e o K L i Ψ →
          ∃ d, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o d a b) ∧
            ∀ c, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o c a b) → SameRow Q c d
      (∃ Φ Ψ, line e Φ F' ∧ line r Ψ G' ∧ ¬ JointWeight Q e o K L r Φ ∧
        ¬ JointWeight Q e o K L e Ψ) ∧
      (∃ Φ, Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧ live Φ ∧
        ∀ s R', Turn Q e o s → TableAction K R' → TableAction L R' →
          R' e e → AxisPhase Q e o R' s → ¬ ∃ h, JointGain Q e o R' Φ h) := by
  obtain ⟨x,H',F',G',A',B',C',D',U',V',W',R',S',pair,first,second,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,ck,dk,back,td,tu,tv,tw,sq,mix,other,read,actions⟩ :=
    particle_coupling_basis w kc lp two three four neg opp ph tp tl rl gap roots
  have select := particle_coupling_select w kc two three mm mn me ne diff actions
  obtain ⟨allowed,law⟩ := particle_alternating_read w kc lp two three four neg tl rl gap sq mix
  exact ⟨x,F',G',A',B',R',S',pair,first,second,hf,hg,ha.1,hb.1,ff,fg,ck,dk,back,
    sq,mix,allowed,law,
    fun _ _ => particle_alternating_center w kc lp two three pair hf.1 hg.1 roots actions,actions,select,
    particle_alternating_class w kc lp two three four select first second neg hf hg⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAlternatingReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- From the locked return equalities to the simultaneous motion of
    all hidden responses, their two weight lines and a mixed example. -/
theorem particle_alternating_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=

      ∃ f r t k g h l p, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t l g ∧ am_mul Q e o t p r ∧ IntrinsicSum Q e l p ∧
      (∃ d, am_mul Q e o t d e ∧ IntrinsicSum Q d l o ∧ IntrinsicSum Q d p e) ∧
      ¬ SameRow Q p l ∧ (∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a l ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b l) ∧
      PlaneFrame Q e o e e f ∧
      SharedAtom Q e o K L (PowerSpace Q e o K e) ∧ SharedAtom Q e o K L (PowerSpace Q e o K r) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        (∃ z, IntrinsicSum Q b z a ∧ NormAt Q e o z t ∧
          ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L z I F R) ∧
        ∃ m n, am_mul Q e o a a m ∧ am_mul Q e o b b n ∧
        ¬ SameRow Q m e ∧ ¬ SameRow Q n e ∧ ¬ SameRow Q m n ∧
        am_mul Q e o m m n ∧ am_mul Q e o n n m ∧ am_mul Q e o m n e ∧
        (∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n) ∧
        ∃ x F' G' A' B' R' S',
        PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
        (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
        (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
        (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
        PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
        SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
        TableAction K R' ∧ TableAction K S' ∧ (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
        (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
        (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
        (∃ Φ, ProductReading Q e o K L Φ ∧
            (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
            (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
          (∀ Φ, ProductReading Q e o K L Φ →
            (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
            (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
            (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
            (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
        (∀ Φ Ψ, AreaProduct Q e o f Φ F' → AreaProduct Q e o f Ψ G' →
          ∀ T', (TableAction K T' ∧ JointGain Q e o T' Φ e ∧ JointGain Q e o T' Ψ e) ↔
            (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H')) ∧
        (∀ T', (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H') ↔
          Equivalent T' (am_mul Q e o e) ∨ Equivalent T' (am_mul Q e o m) ∨
            Equivalent T' (am_mul Q e o n)) ∧
        (∀ Φ, Coupling Q e o t K Φ ↔
            (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
            (∀ x, PowerSpace Q e o K r (Φ x))) ∧
        (∀ Z', PowerSpace Q e o K e Z' → ∃ Φ, Coupling Q e o t K Φ ∧
          (∀ x, Φ x x o) ∧ AreaProduct Q e o f Φ Z' ∧
          ∀ Ψ, AreaProduct Q e o f Ψ Z' → ∀ x, Equivalent (Φ x) (Ψ x)) ∧
        (∀ R', TableAction K R' → ∃ d, PlaneDet Q e o f R' d ∧ NormAt Q e o d e ∧
          (∀ c, PlaneDet Q e o f R' c → SameRow Q c d) ∧
          ∀ x y u v a b, R' x u → R' y v → wa Q e f o x y a →
            am_mul Q e o d a b → wa Q e f o u v b) ∧
        (∃ s, Turn Q e o s) ∧
        (∀ s, Turn Q e o s → ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e e ∧ AxisPhase Q e o R' s) ∧
        (∀ Φ, Coupling Q e o t K Φ →
          ((∀ x, Φ x x o) ↔ ∃ Z', PowerSpace Q e o K e Z' ∧ AreaProduct Q e o f Φ Z' ∧
            ∀ W', PowerSpace Q e o K e W' → AreaProduct Q e o f Φ W' → Equivalent Z' W') ∧
          (∀ s, (∀ x y a b, Φ x y a → Φ y x b → am_mul Q e o s a b) ↔
            Aligned Q e s ∧ ∀ x y, Φ x y o) ∧
          (∀ s R', NormAt Q e o s e → Equivalent R' (am_mul Q e o s) →
            ∀ h, rpow_at Q e o s t h → JointGain Q e o R' Φ h) ∧
          ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) → ∀ j, SectionOrder Q e o K j →
            ((∀ s R', NormAt Q e o s e → Equivalent R' (am_mul Q e o s) →
              ∀ h, rpow_at Q e o s j h → JointGain Q e o R' Φ h) ↔ SameRow Q j t)) ∧
          ∀ Z', PowerSpace Q e o K e Z' → AreaProduct Q e o f Φ Z' →
            (∀ R' d h k, TableAction K R' → PlaneDet Q e o f R' d →
              Aligned Q e h → am_mul Q e o d h k →
              (MotionGain Q e o R' Z' h ↔ JointGain Q e o R' Φ k)) ∧
            (∀ i j, rc_count Q e o i → IntrinsicSum Q i e j →
              (AxisWeight Q e o K L i Z' ↔ JointWeight Q e o K L j Φ)) ∧
            ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) ↔ ∃ y b, Z' y b ∧ ¬ SameRow Q b o) ∧
            ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
              (∀ s R', Turn Q e o s → TableAction K R' → TableAction L R' → R' e e →
                AxisPhase Q e o R' s → ((∃ h, JointGain Q e o R' Φ h) ↔
                  JointWeight Q e o K L e Φ ∨ JointWeight Q e o K L r Φ)) ∧
              ∀ i, SectionOrder Q e o K i → (JointWeight Q e o K L i Φ ↔
                (SameRow Q i e ∧ JointWeight Q e o K L e Φ) ∨
                (SameRow Q i r ∧ JointWeight Q e o K L r Φ)))) ∧
        let live := fun Φ : X → X → X → Prop => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
        let line := fun i Φ Z' => Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧
          AreaProduct Q e o f Φ Z' ∧ live Φ ∧ JointWeight Q e o K L i Φ ∧
          ∀ Ψ, Coupling Q e o t K Ψ → (∀ x, Ψ x x o) → JointWeight Q e o K L i Ψ →
            ∃ d, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o d a b) ∧
              ∀ c, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o c a b) → SameRow Q c d
        (∃ Φ Ψ, line e Φ F' ∧ line r Ψ G' ∧ ¬ JointWeight Q e o K L r Φ ∧
          ¬ JointWeight Q e o K L e Ψ) ∧
        (∃ Φ, Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧ live Φ ∧
          ∀ s R', Turn Q e o s → TableAction K R' → TableAction L R' →
            R' e e → AxisPhase Q e o R' s → ¬ ∃ h, JointGain Q e o R' Φ h)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨h,opp⟩ := (an_group w).reversible.onto r o
  obtain ⟨d,p,l,td,tp,tl,dp,dl,diff,gap,sum,_⟩ := particle_third_balance w two three neg
  have rl := az_diff_axis w (ad_axis w (am_reverse w td)) (ad_axis w (am_zero_left (x:=e))) dl
  obtain ⟨_,lin,quad,_⟩ := particle_four_atoms w kc lp two three four
  refine ⟨f,r,t,k,g,h,l,p,two,three,four,neg,opp,tl,tp,gap,⟨d,td,dl,dp⟩,diff,sum,
    particle_composition_obstruction w two diff,particle_primitive_basis w,lin,quad,
    sixth_pair w,?_⟩
  intro a b ph
  obtain ⟨_,ca,cb,_⟩ := particle_factor_six w ph
  obtain ⟨z,bz,norm,_,graph⟩ := particle_factor_gap w kc lp two three ph
  obtain ⟨m,_,aa,_⟩ := particle_trace_phase w ph neg
  obtain ⟨n,_,bb,_⟩ := particle_trace_phase w (sixth_reverse w ph) neg
  obtain ⟨me,ne,dist,mm,nn,mn,roots⟩ := particle_center_roots w ph aa bb
  exact ⟨ca,cb,⟨z,bz,norm,graph⟩,m,n,aa,bb,me,ne,dist,mm,nn,mn,roots,
    particle_alternating_frame w kc lp two three four neg opp ph tp tl rl gap roots mm mn me ne dist⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_alternating_return
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_center_return
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_composition_return
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_coupling_return
