import ParticleJointPair
import ParticleJointTransport
import ParticleJointCarry
import ParticleJointReturnLine
import ParticleJointReference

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

theorem particle_joint_relabel
    (same : ∀ F' j p, JointMode Q e o K U' V' j p F' ↔ JointMode Q e o K R' S' j p F')
    (grid : JointWitnesses Q e o r t g h K L U' V') :
    JointWitnesses Q e o r t g h K L R' S' := by
  obtain ⟨x,H',F',B',A',D',G',ho,fe,br,ar,dt,gt,zeros⟩ := grid
  exact ⟨x,H',F',B',A',D',G',⟨(same _ _ _).mp ho.1,ho.2⟩,⟨(same _ _ _).mp fe.1,fe.2⟩,
    ⟨(same _ _ _).mp br.1,br.2⟩,⟨(same _ _ _).mp ar.1,ar.2⟩,
    ⟨(same _ _ _).mp dt.1,dt.2⟩,⟨(same _ _ _).mp gt.1,gt.2⟩,zeros⟩

/-- Any live centered section fixed by a complementary motion is in
    the same shared class as the reference. The transported pair and
    the given pair agree on all tests, including the full quadratic line. -/
theorem particle_joint_align (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (sh : SectionSpan Q e o (fun _ => True) K H') (zero : H' o o)
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) (keep : SectionMove R' H' H') :
    JointMode Q e o K R' S' r r H' ∧ JointWitnesses Q e o r t g h K L R' S' ∧
    ∀ J', JointMode Q e o K R' S' r r J' → ∃ p, SectionRatio Q e o H' J' p := by
  obtain ⟨a,b,six⟩ := sixth_pair w
  obtain ⟨B',A',C',pb,_,line,frame,ca,dc,sum,fixed,grid,axis⟩ :=
    particle_joint_reference w kc lp two three four neg opp six
  have test : ∃ Z', SplitMotion Q K H' Z' := ⟨R',ck,keep,S',dk,back⟩
  obtain ⟨_,order,thermal⟩ := particle_factor_agreement w kc lp two three four sh zero live
  obtain ⟨ph,zh⟩ := order.mp test
  obtain ⟨_,_,_,_,_,po,lo,wo,move⟩ := thermal.mp test
  have resolved := particle_orbit_preserve w kc lp two three four
    (particle_orbit_marked w kc lp po lo wo) sh move
  have bh := (particle_orbit_class w kc lp two three four line resolved).mpr
    ⟨⟨r,pb,ph⟩,fun _ => zh,fun _ => frame⟩
  obtain ⟨T',U',V',kt,lt,cu,dv,next,hold,⟨_,na,ratio⟩,matching⟩ :=
    particle_joint_transport w kc lp two three pb.1 sh bh ca dc sum fixed
  have same := (particle_joint_pair w kc lp two three four sh zero live
    cu dv next hold ck dk back keep).2
  have all := particle_joint_carry w kc lp two three four kt lt matching grid
  have unique := particle_joint_return_line w kc lp two three pb.1 sh kt lt na ratio matching axis
  have inv := particle_factor_inverse w kc lp ck dk back
  have peak := (particle_joint_peak w kc lp two three neg opp ck dk back inv).1
  exact ⟨⟨ph,(peak _ sh).mpr keep⟩,particle_joint_relabel same all,
    fun J' jm => unique J' ((same J' r r).mpr jm)⟩

#print axioms particle_joint_relabel
#print axioms particle_joint_align
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
