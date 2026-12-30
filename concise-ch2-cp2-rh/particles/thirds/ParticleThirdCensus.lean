import ParticleJointReturn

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

/-- The quadratic responses give two possibilities, with preservation
    itself detecting which one. No guarantee of a gain on a mixture. -/
theorem particle_third_classify (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (tp : am_mul Q e o t p r) (tn : am_mul Q e o t n g)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (pf : PowerSpace Q e o K r F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o) :
    ∀ q, CensusGain Q e o K R' S' F' q ↔
      (SameRow Q q p ∧ SectionMove R' F' F') ∨ (SameRow Q q n ∧ TraceGain Q e o R' S' F' g) := by
  have inv := particle_factor_inverse w kc lp ck dk back
  have peak := (particle_joint_peak w kc lp two three neg opp ck dk back inv).1 F' pf.1
  have nt := roc_live w (rc_succ (count_one w) two) three
  intro q
  refine (particle_third_census w kc two three pf live).trans ?_
  constructor
  · rintro ⟨u,tq,resp⟩
    obtain ⟨A',B',pa,pb,eq,ar,bg⟩ :=
      (particle_joint_power w kc lp two three neg opp ck dk back inv).1 F' pf
    obtain ⟨x,z,fx,nz⟩ := live
    have diff := (particle_trace_distinct w two three neg opp).1
    rcases particle_trace_choice w kc two three ck dk diff pf.1 pa.1 pb.1 eq ar bg resp fx nz with ur|ug
    · exact .inl ⟨(am_cancel w nt tq tp).mpr ur,peak.mp (particle_trace_row w resp (am_rev ur))⟩
    exact .inr ⟨(am_cancel w nt tq tn).mpr ug,particle_trace_row w resp (am_rev ug)⟩
  rintro (⟨qp,keep⟩|⟨qn,drop⟩)
  · exact ⟨r,am_move w tp am_refl (am_rev qp) am_refl,peak.mpr keep⟩
  exact ⟨g,am_move w tn am_refl (am_rev qn) am_refl,drop⟩

#print axioms CensusGain
#print axioms particle_third_census
#print axioms particle_third_classify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
