import BYgOne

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

variable {W₀ : X → X → (X → X → Prop) → Prop}

/-- An earlier finite calculation persists on the very grid where
    the size comparison is made. -/
theorem byg_meet (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (box : BZkBox Q e o A B C y)
    (late : BYgLate Q e o f K L A B h W₀) :
    BYgLate Q e o f K L A B h (fun r c H => BZkRead Q e o r C H y ∧ W₀ r c H) := by
  obtain ⟨s,hs,_,_,read⟩ := box
  intro b hb
  obtain ⟨l,hl,bl,sl⟩ := bzk_gather w hb hs
  refine bv_map (late l hl) ?_
  rintro p hp ⟨m,r,c,lr,all,obs⟩
  obtain ⟨_,_,pp,⟨hr,⟨ar,br,wide⟩,_⟩,_⟩ := all o _ (bo_begin am_refl)
  exact ⟨m,r,c,within_trans w bl lr,all,
    (bye_window w kc lc hr ar br hp wide pp C y).mpr
      (bzk_extend w (within_trans w sl lr) (fun _ _ _ hit => hit) read),obs⟩

/-- The challenger y must be reached from x on the same grid
    where it gives a numerical gain over the original seeds. -/
theorem byg_test (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BYgOften Q e o f K L A B h i G (fun r c H =>
      BZkRead Q e o r (fun a => C a ∨ SameRow Q x a) H y ∧ BYgOne Q e o C y r c H) ↔
      BZkBox Q e o A B (fun a => C a ∨ SameRow Q x a) y ∧ ¬ BZkBox Q e o A B C y := by
  constructor
  · intro often
    obtain ⟨_,_,r,_,_,⟨hp,_,pp,⟨hr,⟨ar,br,wide⟩,_⟩,_⟩,read,_⟩ := often o (rc_null am_refl)
    refine ⟨⟨r,hr,ar,br,(bye_window w kc lc hr ar br hp wide pp _ _).mp read⟩,?_⟩
    refine ((byg_fresh (C:=C) (x:=y) w kc lc hA hB mask nh path).mp ?_).2
    intro b hb
    obtain ⟨p,m,s,c,bs,grid,_,gain⟩ := often b hb
    exact ⟨p,m,s,c,bs,grid,gain⟩
  rintro ⟨box,no⟩
  exact byg_often w path (byg_meet w kc lc box
    (byg_one w kc lc hA hB mask nh ((bzk_closed w).1 y box) no))

#print axioms byg_meet
#print axioms byg_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
