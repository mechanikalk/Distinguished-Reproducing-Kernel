import ParticleSectorSpan
import ParticleAxisGenerate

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

/-- One live homogeneous section generates the entire scaling
    order under joint motions, addition and scalar multiplication. -/
theorem particle_generate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (space : SharedSpace Q e o K L 𝒮) (mem : 𝒮 F') (power : SectionPower Q e o F' j)
    (hit : F' x z) (nz : ¬ SameRow Q z o)
    (target : PowerSpace Q e o K j G') : 𝒮 G' := by
  have order : SectionOrder Q e o K j := ⟨F',space.1 _ mem,⟨x,z,hit,nz⟩,power⟩
  obtain ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,_,_,_,_,take⟩ := particle_reference w kc two three
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  have flat : ∀ s y, FramePoint Q e o f y e s → A' y e ∧ B' y t ∧ C' y t ∧ D' y e := by
    rintro s y ⟨_,_,_,sf,ey⟩
    exact take y e t t e (particle_column_law w kc two three (ap_coordinates w ey sf am_unit).1
      am_one_left am_one_left (am_one_right w rt) (am_one_right w rt))
  rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
  · have mem' : 𝒮 A' := particle_axis_generate w kc lp two three four space mem
      (particle_power_rows w power jo) hit nz ⟨aa,pa⟩ (fun _ _ pt => (flat _ _ pt).1)
    exact particle_space_recover w kc lp two three (fun x _ _ _ => x)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ x _ _ _ => x)
      space mem' pa (rc_null am_refl)
      (fun _ _ _ _ _ law => (take _ _ _ _ _ law).1) target.1
      (fun _ _ _ _ _ _ val law => (particle_pure_coeff w kc two three target.1 val law).1
        (particle_power_rows w target.2 jo))
  · have mem' : 𝒮 B' := particle_axis_generate w kc lp two three four space mem
      (particle_power_rows w power je) hit nz ⟨bb,pb⟩ (fun _ _ pt => (flat _ _ pt).2.1)
    exact particle_space_recover w kc lp two three (fun _ x _ _ => x)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ x _ _ => x)
      space mem' pb (count_one w)
      (fun _ _ _ _ _ law => (take _ _ _ _ _ law).2.1) target.1
      (fun _ _ _ _ _ _ val law => (particle_pure_coeff w kc two three target.1 val law).2.1
        (particle_power_rows w target.2 je))
  · have mem' : 𝒮 C' := particle_axis_generate w kc lp two three four space mem
      (particle_power_rows w power jr) hit nz ⟨cc,pc⟩ (fun _ _ pt => (flat _ _ pt).2.2.1)
    exact particle_space_recover w kc lp two three (fun _ _ x _ => x)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x _ => x)
      space mem' pc (rc_succ (count_one w) two)
      (fun _ _ _ _ _ law => (take _ _ _ _ _ law).2.2.1) target.1
      (fun _ _ _ _ _ _ val law => (particle_pure_coeff w kc two three target.1 val law).2.2.1
        (particle_power_rows w target.2 jr))
  have mem' : 𝒮 D' := particle_axis_generate w kc lp two three four space mem
    (particle_power_rows w power jt) hit nz ⟨dd,pd⟩ (fun _ _ pt => (flat _ _ pt).2.2.2)
  exact particle_space_recover w kc lp two three (fun _ _ _ x => x)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x => x)
    space mem' pd (rc_succ (rc_succ (count_one w) two) three)
    (fun _ _ _ _ _ law => (take _ _ _ _ _ law).2.2.2) target.1
    (fun _ _ _ _ _ _ val law => (particle_pure_coeff w kc two three target.1 val law).2.2.2
      (particle_power_rows w target.2 jt))

#print axioms particle_generate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
