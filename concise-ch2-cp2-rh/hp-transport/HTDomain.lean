import HTSelf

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

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

variable {A B C E G J N P' S : X × (α → X)}
variable {U V W Y Z : (X × (α → X)) × (X × (α → X))}

/-- An output may be replaced exactly when its readings agree on every
    input of this graph. No separation premise on the domain. -/
theorem ht_domain (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (uv : HTAction Q e o F R U V) (rz : HTValid Q e Z) :
    HTAction Q e o F R U Z ↔
      ∀ W Y, HTAction Q e o F R W Y → ∀ a b,
        HTPair Q e o F V W a → HTPair Q e o F Z W b → SameRow Q a b := by
  obtain ⟨ru,rv,compare⟩ := ht_symmetric w idx uv
  constructor
  · intro uz W Y wy a b vw zw
    obtain ⟨t,uy⟩ := ht_pair_total w idx ru (ht_symmetric w idx wy).2.1
    exact am_trans (compare W Y wy a t vw uy)
      (am_rev ((ht_symmetric w idx uz).2.2 W Y wy b t zw uy))
  intro agree
  refine (ht_self w idx).mpr ⟨ru,rz,?_⟩
  intro W Y wy b t zw uy
  obtain ⟨a,vw⟩ := ht_pair_total w idx rv (ht_symmetric w idx wy).1
  exact am_trans (am_rev (agree W Y wy a b vw zw)) (compare W Y wy a t vw uy)

#print axioms ht_domain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
