import ParticleJointAxis
import ParticleJointFrame
import ParticleJointPeak
import ParticleJointOnly
import ParticleJointWitnesses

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

/-- One pair of motions realizes all six joint responses at one point.
    Its fixed quadratics are confined to one scalar line. -/
theorem particle_joint_reference (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) :
    ∃ H' R' S', PowerSpace Q e o K r H' ∧ H' o o ∧ ResolvedLine Q e o K L H' ∧
      FrameZeros Q e o H' ∧ TableAction K R' ∧ TableAction K S' ∧
      (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧ SectionMove R' H' H' ∧
      JointWitnesses Q e o r t g h K L R' S' ∧
      (∀ J', JointMode Q e o K R' S' r r J' → ∃ p, SectionRatio Q e o H' J' p) := by
  obtain ⟨x,F',G',A',B',D',U',pair,first,second,pf,pg,pa,pb,pd,pu,wb,fx,gx,ax,bx,dx,ux,
    ff,fg,fa,fb,bo,frame,line,rf,ra,rd,ru⟩ := particle_joint_frame w kc lp two three four
  obtain ⟨R',S',test,dual,_,_,back,inv,_,fr,gr,fs,gs,_⟩ :=
    particle_factor_complete w kc lp two three pair pb.1 fg ph
  have fixed := (particle_joint_peak w kc lp two three neg opp test.1 dual.1 back inv).1
  refine ⟨B',R',S',pb,bo,line,frame,test.1,dual.1,back,test.2.1,?_,?_⟩
  · obtain ⟨H',hp,wh,all⟩ := particle_line_constant w kc lp two three
    obtain ⟨zero,one⟩ := particle_joint_low w kc lp two three test.1 dual.1 back
    obtain ⟨m,bm,aa,am⟩ := particle_trace_phase w ph neg
    have rev := sixth_reverse w ph
    obtain ⟨n,an',bb,bn⟩ := particle_trace_phase w rev neg
    obtain ⟨_,mn⟩ := (an_group w).reversible.toProbeSum.total m n
    have mg := (ag_rows w am_refl am_refl
      (an_unique w (raq_neg_add w bm an' rev.2.1 mn) neg)).mp mn
    have ar := particle_trace_gain_product w kc two three pf.1 pf.1 ff fr fr aa
    have az := particle_trace_gain_product w kc two three pf.1 pf.1 ff fs fs bb
    have br := particle_trace_gain_product w kc two three pf.1 pg.1 fg fr gr ph.2.2
    have bz := particle_trace_gain_product w kc two three pf.1 pg.1 fg fs gs rev.2.2
    have ta := particle_trace_gain_add w ar az mg
    have tb := particle_trace_gain_add w br bz two
    have td := particle_trace_gain_add w
      (particle_trace_gain_product w kc two three pf.1 pa.1 fa fr ar am)
      (particle_trace_gain_product w kc two three pf.1 pa.1 fa fs az bn)
      (particle_trace_twice w neg two opp)
    have tu := particle_trace_gain_add w
      (particle_trace_gain_product w kc two three pf.1 pb.1 fb fr br (am_one_right w rev.1))
      (particle_trace_gain_product w kc two three pf.1 pb.1 fb fs bz (am_one_right w ph.1)) ph.2.1
    have rh := particle_orbit_marked w kc lp hp ⟨x,e,all x,am_one_live w⟩ wh
    obtain ⟨zh,zf,za,zb,zd,zu⟩ := particle_orbit_patterns w kc lp two three hp.1 pf.1 pg.1
      pa.1 pb.1 pd.1 pu.1 pair all ff fg fa fb
    exact ⟨x,H',F',B',A',D',U',⟨⟨hp,zero _ hp⟩,all x,rh⟩,⟨⟨pf,one _ pf⟩,fx,rf⟩,
      ⟨⟨pb,tb⟩,bx,line⟩,⟨⟨pa,ta⟩,ax,ra⟩,⟨⟨pd,td⟩,dx,rd⟩,⟨⟨pu,tu⟩,ux,ru⟩,
      zh,zf,zb,za,zd,zu⟩
  intro J' jm
  exact particle_joint_axis w kc lp two three four ph pair first second test.1 fr gr
    pb wb line.2.1 J' jm.1 ((fixed J' jm.1.1).mp jm.2)

#print axioms particle_joint_reference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
