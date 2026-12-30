import ParticleTraceReturn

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

/-- The two scalar phases give actual motions satisfying the same
    complementary sum as the two motions on distinct directions. -/
theorem particle_joint_scalar_actions (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ph : SixthPair Q e o a b) :
    TableAction K (am_mul Q e o a) ∧ TableAction K (am_mul Q e o b) ∧
    ∀ x y z, am_mul Q e o a x y → am_mul Q e o b x z → IntrinsicSum Q y z x := by
  have star := (particle_factor_six w ph).1
  exact ⟨(hs_phase_central w kc lp star ph.2.2 (R:=am_mul Q e o a) (fun _ _ => Iff.rfl)).1,
    (hs_phase_central w kc lp (am_star_rev w star) (am_reverse w ph.2.2)
      (R:=am_mul Q e o b) (fun _ _ => Iff.rfl)).1,
    fun _ _ _ ax bx => ad_right w (an_group w) ph.2.1 ax bx am_one_left⟩

/-- Homogeneity determines the gain of a scalar motion on every output. -/
theorem particle_joint_scalar_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (eq : Equivalent R' (am_mul Q e o a))
    (pf : PowerSpace Q e o K j F') (pow : rpow_at Q e o a j p) :
    MotionGain Q e o R' F' p := by
  intro x y u v xy fx fy
  obtain ⟨z,pz,fz⟩ := particle_power_gain w pf.2 pow x y u ((eq x y).mp xy) fx
  exact am_move w pz am_refl am_refl (particle_section_single w kc two three pf.1 fz fy)

theorem particle_joint_scalar_linear (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : SixthPair Q e o a b) (pf : PowerSpace Q e o K e F') :
    MotionGain Q e o (am_mul Q e o a) F' a :=
  particle_joint_scalar_gain w kc two three (R':=am_mul Q e o a) (a:=a)
    (fun _ _ => Iff.rfl) pf (rpow_one w (ad_axis w ph.2.2))

/-- If one motion is scalar, its inverse is forced on the whole plane.
    All quadratics then have the negative unit response and all cubics
    have twice that response, independently of their coefficients. -/
theorem particle_joint_scalar (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (eq : Equivalent R' (am_mul Q e o a)) :
    Equivalent S' (am_mul Q e o b) ∧
      (∀ F', PowerSpace Q e o K r F' → TraceGain Q e o R' S' F' g) ∧
      (∀ F', PowerSpace Q e o K t F' → TraceGain Q e o R' S' F' h) := by
  obtain ⟨ak,bk,sum⟩ := particle_joint_scalar_actions w kc lp ph
  have inv := particle_factor_inverse w kc lp ck dk back
  have other := particle_factor_inverse w kc lp ak bk sum
  have dual : Equivalent S' (am_mul Q e o b) :=
    fun x y => (inv y x).symm.trans ((eq y x).trans (other y x))
  have rev := sixth_reverse w ph
  obtain ⟨m,bm,aa,am⟩ := particle_trace_phase w ph neg
  obtain ⟨n,an',bb,bn⟩ := particle_trace_phase w rev neg
  have sqA := rpow_succ (rpow_one w rev.1) two aa
  have sqB := rpow_succ (rpow_one w ph.1) two bb
  obtain ⟨_,mn⟩ := (an_group w).reversible.toProbeSum.total m n
  have mg := (ag_rows w am_refl am_refl
    (an_unique w (raq_neg_add w bm an' rev.2.1 mn) neg)).mp mn
  refine ⟨dual,?_,?_⟩
  · intro F' pf
    exact particle_trace_gain_add w (particle_joint_scalar_gain w kc two three eq pf sqA)
      (particle_joint_scalar_gain w kc two three dual pf sqB) mg
  intro F' pf
  exact particle_trace_gain_add w (particle_joint_scalar_gain w kc two three eq pf (rpow_succ sqA three am))
    (particle_joint_scalar_gain w kc two three dual pf (rpow_succ sqB three bn))
    (particle_trace_twice w neg two opp)

#print axioms particle_joint_scalar_actions
#print axioms particle_joint_scalar_gain
#print axioms particle_joint_scalar_linear
#print axioms particle_joint_scalar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
