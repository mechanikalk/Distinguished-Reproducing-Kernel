import BYgRoom
import BYgRecover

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The *same* two gains grow without bound for a strict descent
    of a free y. The two lists are constructed before the prime. -/
theorem byg_increase (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (live : BULive Q e o A B y)
    (free : BUFree Q e o A B (BZkBox Q e o A B C) y)
    (yz : BZkBox Q e o A B (fun a => C a ∨ SameRow Q y a) z)
    (nz : ¬ BZkBox Q e o A B C z)
    (back : ¬ BZkBox Q e o A B (fun a => C a ∨ SameRow Q z a) y)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l) :
    BYgLate Q e o f K L A B h (BYgPair Q e o C y z k l) := by
  have old := bzk_closed (C:=C) (A:=A) (B:=B) w
  have obs : ∀ T a, BZkBox Q e o A B T a ↔ BZkBox Q e o A B T a :=
    fun _ _ => ⟨fun h => h,fun h => h⟩
  have upper := fun a => bzk_span (y:=a) w hA hB obs old (obs C) live
  have mid := fun a => bzk_span (y:=a) w hA hB obs old (obs C) ((bzk_closed w).1 z yz)
  obtain ⟨F,T,first,second,low,high⟩ :=
    byg_lists w hA hB mask nh old live free ((upper z).mp yz) nz
      (fun zy => back ((mid y).mpr zy)) hk kl
  exact byg_room w kc lc hA hB mask nh yz first second
    (fun a b hit => ⟨(mid a).mpr (low a b hit).1,(low a b hit).2⟩)
    (fun a b hit => ⟨(upper a).mpr (high a b hit).1,fun za => (high a b hit).2 ((mid a).mp za)⟩)

#print axioms byg_increase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
