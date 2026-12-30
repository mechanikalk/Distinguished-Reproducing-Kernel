import HVSingle
import HVSecant

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {U V H G Y Z J R₀ R₁ : X}
variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (α → X) → (α → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {χ θ : α → X} {ν : α}
variable {l w' d' z' s' v' c' y' j' r' t' x' h' q' u' a' b' g' m' n' k'₀ : X}

variable {C₀ : X → X → X → X → X → X → X → X → X → X → Prop}

/-- The diagonal sums of the old columns and their changes, with
    both shifts on a single specified order. -/
def HVAt (Q : X → X → Prop) (C : X → X → X → X → X → X → X → X → X → X → Prop) (z s c t : X) : Prop :=
  ∃ u h v g U H V G, C z s u h v g U H V G ∧ IntrinsicSum Q u g c ∧ IntrinsicSum Q U G t

theorem hv_at (seq : HVSequence Q e o i q C₀) (val : HVAt Q C₀ z z c t) :
    HVCoefficient Q e o i z q c t := by
  obtain ⟨u,h,v,g,U,H,V,G,path,ug,UG⟩ := val
  exact ⟨u,h,v,g,U,H,V,G,hv_diagonal seq path,ug,UG⟩

theorem hv_values (w : rw_marked Q e o f M D P)
    (seq : HVSequence Q e o i q C₀) (rz : Aligned Q e z) (rs : Aligned Q e s) :
    ∃ c t, HVAt Q C₀ z s c t := by
  obtain ⟨u,h,v,g,U,H,V,G,path⟩ := hv_total w seq rz rs
  obtain ⟨c,ug⟩ := (an_group w).reversible.toProbeSum.total u g
  obtain ⟨t,UG⟩ := (an_group w).reversible.toProbeSum.total U G
  exact ⟨c,t,u,h,v,g,U,H,V,G,path,ug,UG⟩

theorem hv_unique (w : rw_marked Q e o f M D P)
    (seq : HVSequence Q e o i q C₀) (val : HVAt Q C₀ z s c t) :
    HVAt Q C₀ z s c' t' ↔ SameRow Q c' c ∧ SameRow Q t' t := by
  obtain ⟨u,h,v,g,U,H,V,G,path,ug,UG⟩ := val
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,next,next₁,next₂⟩
    obtain ⟨a,_,_,b,d,_,_,k⟩ := hv_single w seq next path
    exact ⟨(an_group w).single ((ag_rows w a b am_refl).mp next₁) ug,
      (an_group w).single ((ag_rows w d k am_refl).mp next₂) UG⟩
  rintro ⟨cc,tt⟩
  exact ⟨u,h,v,g,U,H,V,G,path,(ag_rows w am_refl am_refl cc).mpr ug,
    (ag_rows w am_refl am_refl tt).mpr UG⟩

/-- All shifts, including coincident ones. At different shifts the
    trace difference alone determines the change by rows. -/
def HVArithmetic (Q : X → X → Prop) (e o : X) (C : X → X → X → X → X → X → X → X → X → X → Prop) : Prop :=
  (∀ z s, Aligned Q e z → Aligned Q e s → ∃ c t, HVAt Q C z s c t ∧
    ∀ c' t', HVAt Q C z s c' t' ↔ SameRow Q c' c ∧ SameRow Q t' t) ∧
  ∀ z s d c t c' t' b l, Aligned Q e d → IntrinsicSum Q z d s →
    HVAt Q C z s c t → HVAt Q C s s c' t' → HVAt Q C z z b l →
      SameRow Q c b ∧ HVGap Q e o d c t c' ∧
        (¬ SameRow Q d o → ∀ r, HVGap Q e o d c r c' ↔ SameRow Q r t)

theorem hv_arithmetic (w : rw_marked Q e o f M D P) (seq : HVSequence Q e o i q C₀) :
    HVArithmetic Q e o C₀ := by
  constructor
  · intro z s rz rs
    obtain ⟨c,t,val⟩ := hv_values w seq rz rs
    exact ⟨c,t,val,fun _ _ => hv_unique w seq val⟩
  rintro z s d c t c' t' b l rd zd ⟨_,_,_,_,_,_,_,_,one,ug,UG⟩
    ⟨_,_,_,_,_,_,_,_,two,ug',_⟩ ⟨_,_,_,_,_,_,_,_,base,old,_⟩
  obtain ⟨uu,_,_,gg⟩ := hv_base w seq one base
  obtain ⟨left,_,_,right⟩ := hv_secant w seq rd zd one two
  have gap := hv_gap_add w left right ug UG ug'
  refine ⟨(an_group w).single ((ag_rows w uu gg am_refl).mp ug) old,gap,?_⟩
  obtain ⟨a,dt,ca⟩ := gap
  intro nd r
  constructor
  · rintro ⟨_,dr,cr⟩
    exact (am_cancel w nd dr dt).mpr ((an_group w).cancel cr ca am_refl)
  intro rt
  exact ⟨a,am_move w dt am_refl (am_rev rt) am_refl,ca⟩

#print axioms HVAt
#print axioms hv_at
#print axioms hv_values
#print axioms hv_unique
#print axioms HVArithmetic
#print axioms hv_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
