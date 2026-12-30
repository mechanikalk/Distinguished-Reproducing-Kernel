import BYfSmall
import BYfDown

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

/-- Both comparisons hold at one endpoint. The upper row uses
    the square. The lower one uses its own total of magnitudes. -/
def BYfPair (Q : X → X → Prop) (e o : X) (G H : X → X → Prop) : Prop :=
  ∀ m b, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o b →
    ∃ n u v a s x y, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
      BOTotal Q e o G n u ∧ BOTotal Q e o H n v ∧
      BOTotal Q e o (BSmSize Q e o G) n a ∧ am_mul Q e o n n s ∧
      am_mul Q e o m u x ∧ am_mul Q e o m v y ∧ Box Q e o x a ∧ Box Q e o y s

theorem byf_pair (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : Within Q e o i j) (other : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) j) : BYfPair Q e o G H := by
  intro m b hm nm hb
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src other).2
  have thin := (bo_replace w src src (fun a _ _ ha na => src.2.2 a a _ _ ha na am_refl)
    other am_refl).mp fade
  obtain ⟨d,hd,late⟩ := thin m hm nm
  obtain ⟨l,hl,both⟩ := bb_middle_after w hb hd
  obtain ⟨n,u,a,x,hn,nz,ln,total,cost,mu,box⟩ := byf_small w hA hB mask nh path ij fade hm hl
  obtain ⟨bn,dn,_⟩ := both n ln
  obtain ⟨v,read⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
  obtain ⟨s,_,nn⟩ := cd_mul w hn hn
  obtain ⟨y,mv,_⟩ := am_total w (cd_axis w hm) v
  exact ⟨n,u,v,a,s,x,y,hn,nz,bn,total,read,cost,nn,mu,mv,box,late n v y s hn nz dn read mv nn⟩

#print axioms BYfPair
#print axioms byf_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
