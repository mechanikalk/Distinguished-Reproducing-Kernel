import BYtAverage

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

/-- Every prefix in the outer scan is dominated by the final inner
    scan, so one factor n suffices. -/
theorem byt_double (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G)
    (pos : ∀ a y, rc_count Q e o a → ¬ SameRow Q a o → G a y → rc_count Q e o y)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n)
    (bound : ∀ y v q, BOScan Q e o G o n y → am_mul Q e o m y v →
      am_mul Q e o n n q → Within Q e o v q)
    (sum : BOTotal Q e o G n x) :
    BEBox Q e o m n n x := by
  obtain ⟨y,scan⟩ := bo_exists w data (rc_null am_refl) hn
  have hy := bsz_div_scan w pos scan
  obtain ⟨v,_,my⟩ := cd_mul w hm hy
  obtain ⟨q,hq,nn⟩ := cd_mul w hn hn
  obtain ⟨l,_,nq⟩ := cd_mul w hn hq
  obtain ⟨a,mx,_⟩ := am_total w (cd_axis w hm) x
  refine ⟨a,q,l,mx,nn,nq,byj_uniform_scan w hm hq ?_ sum mx (aq_comm w nq (cd_axis w hq))⟩
  intro i u z hi _ lim prefix' mu
  obtain ⟨hu,uy⟩ := bsz_flat_mono w data pos hi hn lim prefix' scan
  exact be_extent w (within_trans w (be_mono w hm uy mu my) (bound y v q scan my nn))
    (be_self w (count_mul w hm hu mu))

#print axioms byt_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
