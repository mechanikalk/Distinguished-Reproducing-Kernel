import BWsCharge
import BSzScan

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- It suffices to preserve each negative entry in the smaller scan.
    The arbitrary nonnegative entries contribute zero charge. -/
theorem bwy_support_prefix (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (dst : BOData Q e o G)
    (keep : ∀ d y, F d y → Smaller Q e o y o → G d y)
    (hn : rc_count Q e o n) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (cover : BACovers Q e o n l)
    (left : BOScan Q e o (BACharge Q e o F l) o n x)
    (right : BOScan Q e o (BACharge Q e o G l) o n y) : Within Q e o x y := by
  have a := bws_charge w src (fun d _ _ hd nd => src.2.2 d d _ _ hd nd am_refl)
    hn hl nl cover left
  have b := bws_charge w dst (fun d _ _ hd nd => dst.2.2 d d _ _ hd nd am_refl)
    hn hl nl cover right
  have out := bnp_part w (bnp_flip w dst) hl
  refine bsz_scan_le w (bnp_part w (bnp_flip w src) hl) out ?_ a b
  intro d u v hd nd du dv
  rcases hs_row_cases w u o with uo|nu
  · exact ⟨v,bnp_count w dv,an_swap w ((rc_add_zero w uo).mpr am_refl)⟩
  obtain ⟨q,z,hq,dq,⟨r,dr,rz⟩,sign⟩ := du.resolve_left (fun off => nu off.2)
  obtain ⟨hz,qz⟩ := sign.resolve_right (fun off => nu off.2)
  have nz : ¬ SameRow Q z o := fun zo => nu ((am_zero w qz).mpr (.inr zo))
  have hit := keep d r dr ⟨z,hz,nz,rz⟩
  have uv := out.2.2 d d u v hd nd am_refl (.inr ⟨q,z,hq,dq,⟨r,hit,rz⟩,sign⟩) dv
  exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr uv⟩

theorem bwy_support_mass (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (dst : BOData Q e o G)
    (keep : ∀ d y, F d y → Smaller Q e o y o → G d y)
    (mass : BAUnbounded Q e o F) : BAUnbounded Q e o G := by
  intro k hk
  obtain ⟨b,hb,late⟩ := mass k hk
  refine ⟨b,hb,?_⟩
  intro n hn bn
  obtain ⟨avail,lower⟩ := late n hn bn
  refine ⟨avail,?_⟩
  intro l hl nl cover
  obtain ⟨⟨x,part⟩,bound⟩ := lower l hl nl cover
  refine ⟨ba_supply w dst hn hl cover,?_⟩
  intro z y kl full
  exact within_trans w (bound z x kl part)
    (bwy_support_prefix w src dst keep hn hl nl cover part full)

#print axioms bwy_support_prefix
#print axioms bwy_support_mass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
