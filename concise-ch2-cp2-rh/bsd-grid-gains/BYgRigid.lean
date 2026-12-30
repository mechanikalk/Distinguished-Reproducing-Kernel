import BYgOften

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

/-- A unit gain at a single prime forces a use of x and excludes
    recovery of x in the competing bounded calculation. -/
theorem byg_local (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (grid : BYgGrid Q e o A B h i G p m r c)
    (sub : ∀ u, C u → H' u)
    (gain : BYgGain Q e o r c e (BYePoint Q e o p m (BBHit Q e o f K L A B p))
      H' (fun a => C a ∨ SameRow Q x a)) :
    BZkBox Q e o A B (fun a => C a ∨ SameRow Q x a) x ∧
    ¬ BZkRead Q e o r H' (BUPoint Q e o A B) x := by
  obtain ⟨s,scan⟩ := byg_count w kc lc mask path grid
  obtain ⟨hp,_,pp,⟨hr,⟨ar,br,wide⟩,_⟩,hc,_⟩ := grid
  have up := (byg_gain w (fun _ _ pair => bye_point w kc lc hr ar br hp wide pp pair)).mp gain
  obtain ⟨yes,no⟩ := byg_needed w hc (fun _ => byg_limit w hr ar br hp wide pp scan) sub up
  exact ⟨⟨r,hr,ar,br,yes⟩,no⟩

/-- A global recovery would fit one box and persist at every
    larger radius. The lists witnessing growth can change freely. -/
theorem byg_rigid (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (sub : ∀ u, C u → H' u)
    (often : BYgOften Q e o f K L A B h i G
      (fun r c H => BYgGain Q e o r c e H H' (fun a => C a ∨ SameRow Q x a))) :
    BZkBox Q e o A B (fun a => C a ∨ SameRow Q x a) x ∧ ¬ BZkBox Q e o A B H' x := by
  constructor
  · obtain ⟨_,_,_,_,_,grid,gain⟩ := often o (rc_null am_refl)
    exact (byg_local w kc lc mask path grid sub gain).1
  rintro ⟨b,hb,_,_,read⟩
  obtain ⟨_,_,_,_,br,grid,gain⟩ := often b hb
  exact (byg_local w kc lc mask path grid sub gain).2 (bzk_extend w br (fun _ _ _ hit => hit) read)

#print axioms byg_local
#print axioms byg_rigid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
