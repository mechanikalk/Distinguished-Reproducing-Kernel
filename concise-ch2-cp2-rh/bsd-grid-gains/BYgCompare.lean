import BYgStop
import BYgPin
import BYgScale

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

/-- On a single equation compare a free first direction with a root.
    The competing middle seed on the root side is completely unrestricted. -/
theorem byg_compare (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (pt : BUPoint Q e o A B x y)
    (free : BUFree Q e o A B (fun _ => False) x)
    (root : BUPoint Q e o A B a o) :
    ∃ z, ∀ k l, rc_count Q e o k → IntrinsicSum Q k e l →
      BYgLate Q e o f K L A B h (fun r c H =>
        BYgOne Q e o (fun _ => False) x r c H ∧ BYgOne Q e o (fun _ => False) a r c H ∧
        BYgPair Q e o (fun _ => False) x z k l r c H ∧
        ∀ t, ¬ BYgPair Q e o (fun _ => False) a t e e r c H) := by
  have obs : ∀ T b, BZkBox Q e o A B T b ↔ BZkBox Q e o A B T b :=
    fun _ _ => ⟨fun h => h,fun h => h⟩
  have old := (bu_closed (A:=A) (B:=B) w (bu_begin (s:=o) am_refl)).2
  have none := bzk_empty w obs
  have step := (bzk_step w hA hB obs old none (x:=x)).mpr ⟨⟨y,pt⟩,free⟩
  obtain ⟨z,yz,nz,back⟩ := step.2.2 x step.1 step.2.1
  have empty := bzk_closed (A:=A) (B:=B) (C:=fun _ => False) w
  have real := (bzk_step w hA hB obs empty (obs (fun _ => False))).mp step
  refine ⟨z,?_⟩
  intro k l hk kl
  have both := byg_increase w kc lc hA hB mask nh real.1 real.2 yz nz back hk kl
  have pins := byg_pin w kc lc pt ((none x).mp) (byg_pin w kc lc root ((none a).mp) both)
  intro b hb
  refine bv_map (pins b hb) ?_
  rintro p _ ⟨m,r,c,br,all,u,v,more⟩
  exact ⟨m,r,c,br,all,u,v,more,fun _ =>
    byg_stop w kc lc hA hB mask nh (bo_begin am_refl) root (all o _ (bo_begin am_refl))⟩

#print axioms byg_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
