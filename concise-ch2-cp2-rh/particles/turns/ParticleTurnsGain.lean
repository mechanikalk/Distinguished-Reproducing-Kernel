import ParticleTurnsArea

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

/-- A gain in the order of the two maps is exactly visible on the
    diagonal of the second reading. Cancellation of two is legitimate
    at every input, including blank ones. -/
theorem particle_turns_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rh : Aligned Q e h)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (area : ∀ x y u v a, AreaOutput Q e o f H' x u → AreaOutput Q e o f H' y v →
      wa Q e f o x y a → wa Q e f o u v a)
    (transport : ∀ x u v p q, AreaOutput Q e o f H' x u → AreaOutput Q e o f I' x v →
      AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → am_mul Q e o h q p) :
    MotionGain Q e o (AreaOutput Q e o f H') I' h := by
  intro x u a b xu xa ub
  obtain ⟨v,xv,_⟩ := particle_area_total w kc two three pi x
  obtain ⟨p,up,_⟩ := particle_area_total w kc two three pi u
  obtain ⟨q,vq,_⟩ := particle_area_total w kc two three ph v
  obtain ⟨i,ra,vx⟩ := particle_closure_diagonal w kc two three pi xv xa
  obtain ⟨_,rb,pu⟩ := particle_closure_diagonal w kc two three pi up ub
  obtain ⟨_,hi,_⟩ := am_total w rh i
  have qp := transport x u v p q xu xv up vq
  have hit := wa_scale w (area v x q u i vq xu vx) qp hi
  obtain ⟨c,ha,_⟩ := am_total w rh a
  obtain ⟨_,rc,_⟩ := am_total w (ad_axis w ra) c
  have eq := am_congr w (raq_cross w ra ha rc) hi am_refl am_refl
  have cb := (am_cancel w (ri_two_live w two) rc rb).mpr (am_trans eq (wa_unique w hit pu))
  exact am_move w ha am_refl am_refl cb

/-- Removing the common live normalization leaves the same gain. -/
theorem particle_turns_unscale (w : rw_marked Q e o f M D₀ P)
    (rd : Aligned Q e d) (nd : ¬ SameRow Q d o) (rh : Aligned Q e h)
    (gain : MotionGain Q e o R' (SectionScale Q e o d I') h) :
    MotionGain Q e o R' I' h := by
  intro x y a b xy xa yb
  obtain ⟨p,da,_⟩ := am_total w rd a
  obtain ⟨q,db,_⟩ := am_total w rd b
  obtain ⟨c,ha,_⟩ := am_total w rh a
  have hp := gain x y p q xy ⟨a,xa,da⟩ ⟨b,yb,db⟩
  have cb := (am_cancel w nd (raq_cross w ha da hp) db).mpr am_refl
  exact am_move w ha am_refl am_refl cb

#print axioms particle_turns_gain
#print axioms particle_turns_unscale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
