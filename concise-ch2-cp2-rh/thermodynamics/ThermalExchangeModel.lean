import ThermalExchangeReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Realize both energy changes and their positive difference
    at the very first cell replacement on one closed solution. -/
theorem thermal_exchange_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r s k u G₁ G₂ : X), Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
      IntrinsicSum Q e u o ∧ am_mul Q e o s G₁ u ∧ am_mul Q e o r G₂ u ∧
      ∃ i j E' H' x z m p T S A N U V l h y v n q T' S' A' N' U' V' l' h',
        IntrinsicSum Q o e i ∧ IntrinsicSum Q i e j ∧
        (∀ z, E' z ↔ (SameRow Q e) z ∨ SameRow Q o z) ∧ (∀ z, H' z ↔ CellOutputs Q e o K L (SameRow Q e) z) ∧
        RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h ∧
        RetainedObservation Q e o K L r s k j H' y v n q T' S' A' N' U' V' l' h' ∧
        ro_less Q e o h l' ∧ ∃ a b Z₁ Z₂ A₁ A₂ D C F G k' J R Y Z H I P B' l₁ t₁ l₂ t₂ δ,
          rc_count Q e o a ∧ rc_count Q e o b ∧
          am_mul Q e o a T m ∧ am_mul Q e o a S e ∧ am_mul Q e o b T' n ∧ am_mul Q e o b S' e ∧
          ShellTotal Q e o K L a m G₁ G₂ Z₁ ∧ ShellTotal Q e o K L a e G₁ G₂ Z₂ ∧
          ShellTotal Q e o K L b n G₁ G₂ A₁ ∧ ShellTotal Q e o K L b e G₁ G₂ A₂ ∧
          IntrinsicSum Q D C V ∧ IntrinsicSum Q F G V' ∧
          ro_positive Q e o k' ∧ IntrinsicSum Q T k' T' ∧ IntrinsicSum Q S' k' S ∧
          IntrinsicSum Q D J F ∧ IntrinsicSum Q G R C ∧ ro_positive Q e o J ∧ ro_positive Q e o R ∧
          am_mul Q e o Y Z₁ A₁ ∧ am_mul Q e o Z A₂ Z₂ ∧
          EntropyBand Q e o P Y l₁ t₁ ∧ am_mul Q e o T' l₁ J ∧ am_mul Q e o T t₁ J ∧
          EntropyBand Q e o B' Z l₂ t₂ ∧ am_mul Q e o S l₂ R ∧ am_mul Q e o S' t₂ R ∧
          am_mul Q e o k' H J ∧ am_mul Q e o k' I R ∧ ro_positive Q e o I ∧ ro_less Q e o I H ∧
          ro_positive Q e o δ ∧ IntrinsicSum Q V δ V' ∧ IntrinsicSum Q R δ J := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_exchange_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,k,u,G₁,G₂,two,three,five,eu,sg,rw,_,_,all⟩ := part
  exact ⟨X,Q,e,o,K,L,r,s,k,u,G₁,G₂,ee,origin,solution,two,three,five,eu,sg,rw,
    all o (SameRow Q e) (fun _ start _ => start o am_refl)⟩

#print axioms thermal_exchange_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
