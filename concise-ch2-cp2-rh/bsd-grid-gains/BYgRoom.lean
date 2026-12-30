import BYgLists
import BYgPair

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

/-- The middle and upper families can use different calculations.
    Enlarge the radius once to fit all of them and the link y to z. -/
theorem byg_room (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (link : BZkBox Q e o A B (fun a => C a ∨ SameRow Q y a) z)
    (first : BCuList Q e o A B k F) (second : BCuList Q e o A B l T)
    (low : ∀ a b, F a b → BZkBox Q e o A B (fun u => C u ∨ SameRow Q z u) a ∧
      ¬ BZkBox Q e o A B C a)
    (high : ∀ a b, T a b → BZkBox Q e o A B (fun u => C u ∨ SameRow Q y u) a ∧
      ¬ BZkBox Q e o A B (fun u => C u ∨ SameRow Q z u) a) :
    BYgLate Q e o f K L A B h (BYgPair Q e o C y z k l) := by
  obtain ⟨s,hs,_,_,read⟩ := link
  obtain ⟨a,ha,left⟩ := byg_gather w first (fun _ _ hit => (low _ _ hit).1)
  obtain ⟨b,hb,right⟩ := byg_gather w second (fun _ _ hit => (high _ _ hit).1)
  obtain ⟨q,hq,aq,bq⟩ := bzk_gather w ha hb
  obtain ⟨d,hd,sd,qd⟩ := bzk_gather w hs hq
  refine byg_late w kc lc hA hB mask nh hd ?_
  intro r c H hr ar br dr eq
  have qr := within_trans w qd dr
  have inside := bzk_extend (I:=BUPoint Q e o A B) w (within_trans w sd dr)
    (fun _ _ _ hit => hit) read
  refine ⟨bzk_extend w (bo_inside w) (fun x y pair => (eq x y pair).mpr) inside,
    byg_add w hr ar br eq (fun u v seed pair hit _ base _ _ =>
      base u v (.inl seed) pair hit) first (left r (within_trans w aq qr))
      (fun _ _ hit => (low _ _ hit).2),
    byg_add w hr ar br eq ?_ second (right r (within_trans w bq qr))
      (fun _ _ hit => (high _ _ hit).2)⟩
  rintro u v (seed|zu) pair hit
  · exact fun _ base _ _ => base u v (.inl seed) pair hit
  exact fun S base move line => move z u (inside S base move line) zu

#print axioms byg_room
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
