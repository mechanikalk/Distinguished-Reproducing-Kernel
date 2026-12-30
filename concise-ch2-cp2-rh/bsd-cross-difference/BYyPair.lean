import BYyGrid
import BYyProbe
import BYyShort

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

theorem byy_pair (w : rw_marked Q e o f M D P)
    (first : BCuList Q e o A B i F) (second : BCuList Q e o A B j R)
    (sum : IntrinsicSum Q i j k) :
    ∃ s q I J, BCuList Q e o A B s I ∧ BCuList Q e o A B q J ∧
      (∀ x y, I x y ↔ F x y ∨ R x y) ∧ (∀ x y, J x y ↔ F x y ∧ R x y) ∧
      IntrinsicSum Q s q k ∧ (SameRow Q q o ↔ ∀ x y, F x y → ¬ R x y) := by
  obtain ⟨s,q,I,J,all,both,un,meet,u,ij,sq⟩ := byy_grid w first second
  have sk := (ag_rows w am_refl am_refl ((an_group w).single ij sum)).mp sq
  refine ⟨s,q,I,J,all,both,un,meet,sk,(byy_zero w both).trans ?_⟩
  constructor
  · exact fun none x y fx rx => none x y ((meet x y).mpr ⟨fx,rx⟩)
  intro apart x y xy
  obtain ⟨fx,rx⟩ := (meet x y).mp xy
  exact apart x y fx rx

/-- The actual offset m is at least the intersection count q.
    This includes primes where one or both lists lose points. -/
theorem byy_extra (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (ph : am_mul Q e o p h g) (right : BORepeat Q e o (BUCoeff Q e o A B g) k H)
    (all : BCuList Q e o A B s I) (un : ∀ x y, I x y ↔ F x y ∨ R x y)
    (hq : rc_count Q e o q) (sk : IntrinsicSum Q s q k) :
    ∃ m, rc_count Q e o m ∧ Within Q e o q m ∧
      BYyCopies Q e o A B p k (fun x y => F x y ∨ R x y) G H m := by
  obtain ⟨a,b,c,d,j,base,obs,_,⟨v,hv,js⟩,drop⟩ := byy_short w hA hB hp all
  obtain ⟨m,vm⟩ := (an_group w).reversible.toProbeSum.total v q
  have hm := count_add w hv hq vm
  have jm := az_rotate w js vm sk
  exact ⟨m,hm,⟨v,hv,an_swap w vm⟩,byy_congr un (byy_copies w hA hB mask hp keep
    path ph right hm (fun _ => byy_actual w hA hB mask hp keep base obs drop jm path ph right))⟩

#print axioms byy_pair
#print axioms byy_extra
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
