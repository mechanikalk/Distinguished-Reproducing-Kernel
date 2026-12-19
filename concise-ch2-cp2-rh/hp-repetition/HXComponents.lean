import HXMass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V : (X × (α → X)) × (X × (α → X))}

/-- Test any representative of a signed mode, including its normalization. -/
theorem hx_signed (w : rw_marked Q e o f M D P)
    (ae : am_mul Q e o a s e) (share : HWShare Q e o I F R N U V h s)
    (aa : IntrinsicSum Q a a d) :
    ∀ Y Z, HMEigen Q e o F R (HMCore Q e o F R N) h Y Z →
      ∀ r, HWWeight Q e o F N Y r ↔ am_mul Q e o d r e := by
  obtain ⟨_,_,_,_,_,_,_,_,test,_⟩ := share
  exact fun _ _ ev _ => ((test _ _ ev).2.2 _).trans (hx_half w ae aa)

/-- Both signed components and the remaining square are tested at
    the same unit on the same graph. The count is supplied by the walk. -/
def HXComponents (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop)
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X))) (φ ρ : α → X) (a h s r y : X) : Prop :=
  ∃ g k l d b E, IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧
    HWShare Q e o I F R N ((e,φ),(k,ρ)) ((h,φ),(e,ρ)) h s ∧
    HWShare Q e o I F R N ((e,φ),(l,ρ)) ((g,φ),(e,ρ)) g s ∧
    HWCombine Q e o F N ((e,φ),(k,ρ)) ((e,φ),(l,ρ)) ((e,φ),(o,ρ)) ∧
    IntrinsicSum Q a a d ∧ IntrinsicSum Q r r s ∧ ro_positive Q e o r ∧ am_mul Q e o d r e ∧
    HWWeight Q e o F N ((e,φ),(k,ρ)) r ∧ HWWeight Q e o F N ((e,φ),(l,ρ)) r ∧
    (∀ Y Z, HMEigen Q e o F R (HMCore Q e o F R N) h Y Z →
      ∀ u, HWWeight Q e o F N Y u ↔ am_mul Q e o d u e) ∧
    (∀ Y Z, HMEigen Q e o F R (HMCore Q e o F R N) g Y Z →
      ∀ u, HWWeight Q e o F N Y u ↔ am_mul Q e o d u e) ∧
    HWPart Q e o F N ((e,φ),(o,ρ)) E ∧ HTPair Q e o F E E s ∧ HTPair Q e o F E N s ∧
    IntrinsicSum Q s y e ∧ ro_real_square Q e o y ∧ am_mul Q e o a y b ∧ IntrinsicSum Q b e a ∧
    (SameRow Q y o ↔ HKSame Q e o I E N) ∧ (HKSame Q e o I E N ↔ SameRow Q a e)

theorem hx_components (w : rw_marked Q e o f M D P)
    (ae : am_mul Q e o a s e) (first : HWFirst Q e o I F N ((e,φ),(o,ρ)) s)
    (signs : HWSigns Q e o i I F R N φ ρ z s)
    (rh : Aligned Q e h) (ih : am_mul Q e o i h d) (dd : am_mul Q e o d d z) :
    ∃ r y, HXComponents Q e o I F R N φ ρ a h s r y := by
  obtain ⟨g,_,k,l,hg,diff,_,_,plus,minus,both⟩ := signs h d rh ih dd
  obtain ⟨_,E,y,part,ee,en,sy,py,same,_⟩ := first
  obtain ⟨b,ay,be,test⟩ := hx_residual w ae sy
  obtain ⟨c,aa⟩ := (an_group w).reversible.toProbeSum.total a a
  have left := hx_signed w ae plus aa
  have right := hx_signed w ae minus aa
  obtain ⟨ev,r,_,pr,rr,_,_,_,_⟩ := id plus
  have cr := (hx_half w ae aa).mp rr
  exact ⟨r,y,g,k,l,c,b,E,hg,diff,plus,minus,both,aa,rr,pr,cr,(left _ _ ev r).mpr cr,
    (right _ _ minus.1 r).mpr cr,left,right,part,ee,en,sy,py,ay,be,same,same.symm.trans test⟩

#print axioms hx_signed
#print axioms HXComponents
#print axioms hx_components
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
