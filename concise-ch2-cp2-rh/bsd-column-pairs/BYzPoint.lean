import BYzPack
import BYzSix
import BYzZero
import BYzScale
import BYzMoment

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

/-- At a retained prime every nonzero scale supplies the same
    squared coefficient. Each translated column pays at most six
    times in the sum of squares for this linear term. -/
theorem byz_paid (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hB : Whole Q e o B)
    (mask : BUMask Q e o o B h) (keep : ¬ CountDvd Q e o p h)
    (ab : BUCoeff Q e o o B h p a) (aa : am_mul Q e o a a b)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (six : IntrinsicSum Q v v k)
    (col : BYzSum Q e o p (BYzProd Q e o (BYzTrace Q e o o p) (BYzTrace Q e o o p)) s)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e p)
    (lb : am_mul Q e o l b r) (ks : am_mul Q e o k s t) : Within Q e o r t := by
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  have hh := ((bu_mask w ho hB).2 h mask).1
  have ha := (bu_data w (bu_law w ho hB hh)).2.1 p a hp.1 hp.2.1 ab
  have first := byz_prime w hp ho hB mask keep ab
  have non := byz_nonzero w hp hB mask keep
  have hv := rc_succ (rc_succ (count_one w) two) three
  have trace := byz_trace w hp ho
  refine byz_pack w hp (byz_power w hp hB)
    (fun _ _ _ _ hc cp => byz_six w hp hB non two three six hc cp)
    (byz_product w trace trace) ?_ col (whole_square w ha aa) ?_ le hl
    (count_add w hv hv six) lb ks
  · rintro x z hx ⟨i,j,xi,xj,ij⟩
    have ji := trace.2.2 x x j i hx am_refl xj xi
    exact whole_square w (trace.2.1 x i hx xi) (am_move w ij am_refl ji am_refl)
  rintro x c z hx xp nx hc _ ⟨_,_,_,cube,vv,bt,dc⟩ ⟨_,_,ci,cj,ij⟩
  exact am_congr w aa ij
    (byz_scale_cube w hp hB hx xp nx cube vv bt dc hc first ci)
    (byz_scale_cube w hp hB hx xp nx cube vv bt dc hc first cj)

#print axioms byz_paid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
