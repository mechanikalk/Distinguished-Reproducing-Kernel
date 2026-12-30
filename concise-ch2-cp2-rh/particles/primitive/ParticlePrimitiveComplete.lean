import ParticlePrimitivePhase
import ParticlePrimitiveRead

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

/-- A first output can be completed precisely for labels on the
    critical shell. Its partner is recovered from a global reversal. -/
theorem particle_primitive_complete (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (basis : PlaneFrame Q e o e i j) :
    (∃ G', hs_isometry K (JointReading Q e o i j F' G')) ↔
    ∃ u, ap_value Q e o u u e ∧ ∀ x a, F' x a ↔ ap_value Q e o x u a := by
  constructor
  · rintro ⟨G',iso⟩
    obtain ⟨u,_,source,label,_⟩ := (particle_joint_labels w kc lp basis).mp iso
    exact ⟨u,source.2.1,label⟩
  rintro ⟨u,uu,label⟩
  obtain ⟨v,source,_⟩ := frame_complete w uu (am_one_live w)
  exact ⟨fun x a => ap_value Q e o x v a,(particle_joint_labels w kc lp basis).mpr
    ⟨u,v,source,label,fun _ _ => Iff.rfl⟩⟩

theorem particle_primitive_partner (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (basis : PlaneFrame Q e o e i j) (uu : ap_value Q e o u u e) :
    hs_isometry K (JointReading Q e o i j (fun x a => ap_value Q e o x u a) G') ↔
    ∃ v R', ReverseReading K L R' ∧ (∀ x y, R' x y → K x y e ∧ L x y e) ∧ R' u v ∧
      (∀ x a, G' x a ↔ ap_value Q e o x v a) := by
  constructor
  · intro iso
    obtain ⟨p,v,source,first,second⟩ := (particle_joint_labels w kc lp basis).mp iso
    have pu := particle_label_unique w first (fun _ _ => Iff.rfl)
    have uv := ap_compat w source.2.2.2 pu am_refl am_refl
    obtain ⟨R,rev,cells,h⟩ := (particle_reverse_all w kc lp uu).mp
      ⟨am_one_live w,uu,source.2.2.1,uv⟩
    exact ⟨v,R,rev,cells,h,second⟩
  rintro ⟨v,R,rev,cells,h,second⟩
  exact (particle_joint_labels w kc lp basis).mpr
    ⟨u,v,particle_reverse_frame w kc lp rev cells uu h,fun _ _ => Iff.rfl,second⟩

/-- Existence of even a single companion and the critical-line test
    agree on every primitive label. The actual shared orbit of the
    unit gives a third, independent test. -/
theorem particle_primitive_critical (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (basis : PlaneFrame Q e o e i j)
    (label : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (uu : ap_value Q e o u u n) (read : hs_read Q e o true e u e o q s) :
    ((∃ G', hs_isometry K (JointReading Q e o i j F' G')) ↔ Critical Q e o s) ∧
    (Critical Q e o s ↔ ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' u e) := by
  have crit := (particle_contrast_critical w uu read).1
  have ee : ap_value Q e o e e e := ap_scalar w am_unit
  refine ⟨?_,crit.trans (particle_primitive_orbit w kc lp uu ee).symm⟩
  have complete := particle_primitive_complete w kc lp basis (F':=F')
  constructor
  · intro pair
    obtain ⟨p,pp,other⟩ := complete.mp pair
    have pu := particle_label_unique w other label
    exact crit.mpr (ap_unique w uu (ap_compat w pp pu pu am_refl))
  intro h
  exact complete.mpr ⟨u,ap_compat w uu am_refl am_refl (crit.mp h),label⟩

#print axioms particle_primitive_complete
#print axioms particle_primitive_partner
#print axioms particle_primitive_critical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
