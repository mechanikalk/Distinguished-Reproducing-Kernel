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

/-- Both gaps need only one unit. Even if the lists vary, z and
    the seeds are fixed before the prime or the radius is chosen. -/
theorem byg_recover (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (often : BYgOften Q e o f K L A B h i G (BYgPair Q e o C y z e e)) :
    BZkBox Q e o A B (fun a => C a ∨ SameRow Q y a) z ∧
      ¬ BZkBox Q e o A B C z ∧ ¬ BZkBox Q e o A B (fun a => C a ∨ SameRow Q z a) y := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨_,_,r,_,_,⟨hp,_,pp,⟨hr,⟨ar,br,wide⟩,_⟩,_⟩,read,_⟩ := often o (rc_null am_refl)
    exact ⟨r,hr,ar,br,(bye_window w kc lc hr ar br hp wide pp _ _).mp read⟩
  · refine (byg_rigid (x:=z) (C:=C) w kc lc mask path (fun _ h => h) ?_).2
    intro b hb
    obtain ⟨p,m,r,c,br,grid,_,up,_⟩ := often b hb
    exact ⟨p,m,r,c,br,grid,up⟩
  refine (byg_rigid (x:=y) (C:=C) (H':=fun a => C a ∨ SameRow Q z a)
    w kc lc mask path (fun _ h => .inl h) ?_).2
  intro b hb
  obtain ⟨p,m,r,c,br,grid,_,_,up⟩ := often b hb
  exact ⟨p,m,r,c,br,grid,up⟩

theorem byg_units (w : rw_marked Q e o f M D P)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (late : ∀ k l, rc_count Q e o k → IntrinsicSum Q k e l →
      BYgLate Q e o f K L A B h (BYgPair Q e o C y z k l)) :
    BYgOften Q e o f K L A B h i G (BYgPair Q e o C y z e e) := by
  obtain ⟨l,two⟩ := (an_group w).reversible.toProbeSum.total e e
  intro b hb
  obtain ⟨p,m,r,c,br,grid,read,one,more⟩ :=
    byg_often w path (late e l (count_one w) two) b hb
  exact ⟨p,m,r,c,br,grid,read,one,byg_clip w (count_one w) two more⟩

#print axioms byg_recover
#print axioms byg_units
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
