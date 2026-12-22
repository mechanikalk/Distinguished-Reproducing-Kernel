import ParticleCenterReturn

set_option autoImplicit false
set_option genInjectivity false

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

#print axioms Coupling
#print axioms particle_coupling_inverse
#print axioms particle_coupling_keep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
