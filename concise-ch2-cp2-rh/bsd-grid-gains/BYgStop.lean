import BYgPair
import BRootZero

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

/-- A zero ordinate cannot give both gains at even one grid.
    The intermediate seed is allowed to depend on the prime. -/
theorem byg_stop (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (root : BUPoint Q e o A B a o)
    (grid : BYgGrid Q e o A B h i G p m r c) :
    ¬ BYgPair Q e o (fun _ => False) a z e e r c (BYePoint Q e o p m (BBHit Q e o f K L A B p)) := by
  rintro ⟨read,_,up⟩
  have hp := grid.1
  have pp := grid.2.2.1
  obtain ⟨hr,⟨ar,br,wide⟩,_⟩ := grid.2.2.2.1
  have first := (bye_window w kc lc hr ar br hp wide pp _ _).mp read
  have closed : BUClosed Q e o A B (fun x => SameRow Q x a) :=
    ⟨fun _ xa => bu_live_move w ⟨o,root⟩ (am_rev xa),
      fun _ _ xa xy => am_trans (am_rev xy) xa,fun _ _ _ => broot_line w hA hB mask nh root⟩
  have za : SameRow Q z a := bzk_sound (A:=A) (B:=B) (z:=z)
    (H':=fun u => SameRow Q u a) (C:=fun u => False ∨ SameRow Q a u)
    w (fun _ _ _ hit => hit) first closed (fun _ seed _ => am_rev (Or.resolve_left seed (fun bad => bad)))
  obtain ⟨s,scan⟩ := byg_count w kc lc mask path grid
  have gain := (byg_gain w (fun _ _ pair => bye_point w kc lc hr ar br hp wide pp pair)).mp up
  obtain ⟨start,no⟩ := byg_needed (C:=fun _ => False) (x:=a)
    (H':=fun t => False ∨ SameRow Q z t) w grid.2.2.2.2.1
    (fun _ => byg_limit w hr ar br hp wide pp scan) (fun _ h => h.elim) gain
  refine no (byg_sub ?_ start)
  rintro u v (bad|au) pair hit
  · exact bad.elim
  exact fun _ base _ _ => base u v (.inr (am_trans za au)) pair hit

#print axioms byg_stop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
