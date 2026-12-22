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

/-- Constants contribute twice to the trace. A first-order reading pairs
    with a fixed label, so adding the two images recovers the input reading.
    These conclusions need only the sum law for the two motions. -/
theorem particle_joint_low (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (_lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (_ck : TableAction K R') (_dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) :
    (∀ F', PowerSpace Q e o K o F' → TraceGain Q e o R' S' F' r) ∧
    (∀ F', PowerSpace Q e o K e F' → TraceGain Q e o R' S' F' e) := by
  constructor
  · intro F' pf x y z a b c d _ _ fa fb fc sum
    obtain ⟨i,_,same⟩ := (particle_block_complete w kc two three pf.1).1 pf.2
    have ia := same x a fa
    have ba := am_trans (am_rev (same y b fb)) ia
    have ca := am_trans (am_rev (same z c fc)) ia
    exact (ri_double w two).mpr ((ag_rows w ba ca am_refl).mp sum)
  intro F' pf x y z a b c d xy xz fa fb fc sum
  obtain ⟨i,label⟩ := (particle_primitive_label w kc two three).mp pf
  have xd := ap_add w ((label y b).mp fb) ((label z c).mp fc) (back x y z xy xz) sum
  exact am_move w am_one_left am_refl am_refl (ap_unique w ((label x a).mp fa) xd)

#print axioms particle_joint_low
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
