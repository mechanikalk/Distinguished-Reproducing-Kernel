import BUReading
import BUChain

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- Rank form of BSD for one short equation and its omitted primes. -/
def BUClaim (Q : X → X → Prop) (e o A B h : X) : Prop :=
  ∀ s, rc_count Q e o s →
    (BUIndependent Q e o A B s ↔ BOFades Q e o (BUCoeff Q e o A B h) s)

/-- The open universal question. A blank mask is exactly the singular case
    in ordinary coordinates. The existence of the mask is proved separately. -/
def BUBSD (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → BUClaim Q e o A B h

/-- Which further scans are small? Compare with the possibility of
    a strict enlargement admitting intermediate closed families. -/
def BUStep (Q : X → X → Prop) (e o A B h : X) : Prop :=
  BOThin Q e o (BUCoeff Q e o A B h) ∧
    ∀ s G, BORepeat Q e o (BUCoeff Q e o A B h) s G →
      (BOThin Q e o (BODiv Q e o G) ↔ BUAdvance Q e o A B s)

theorem bu_step (w : rw_marked Q e o f M D P) (law : BUReading Q e o A B h) :
    BUClaim Q e o A B h ↔ BUStep Q e o A B h := by
  have data := law.1
  have refl : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun x _ _ hx nx => data.2.2 x x _ _ hx nx am_refl
  have convert : ∀ i j G, SameRow Q i j → BORepeat Q e o (BUCoeff Q e o A B h) j G →
      (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BOThin Q e o G) :=
    fun _ _ _ ij path => bo_replace w data data refl path ij
  constructor
  · intro eq
    refine ⟨(convert o o _ am_refl (bo_begin am_refl)).mp
      ((eq o (rc_null am_refl)).mp ⟨_,bu_begin am_refl⟩),?_⟩
    intro s G path
    have hs := (bo_layer w data path).1
    obtain ⟨t,st⟩ := (an_group w).reversible.toProbeSum.total s e
    exact (convert t t _ am_refl (bo_more path st)).symm.trans
      ((eq t (rc_succ hs st)).symm.trans (bu_advance w hs st))
  rintro ⟨start,more⟩ t ht
  rcases rc_cases ht with to'|⟨s,hs,st⟩
  · exact ⟨fun _ => (convert t o _ to' (bo_begin am_refl)).mpr start,
      fun _ => ⟨_,bu_begin to'⟩⟩
  obtain ⟨G,path⟩ := law.2.2.1 s hs
  exact (bu_advance w hs st).trans
    ((more s G path).symm.trans (convert t t _ am_refl (bo_more path st)).symm)

#print axioms BUClaim
#print axioms BUBSD
#print axioms BUStep
#print axioms bu_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
