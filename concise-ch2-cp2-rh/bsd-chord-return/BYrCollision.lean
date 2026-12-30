import BYrFree
import BYrTangent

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

/-- If two opposite choices at r produced one signed output, the true
    tangent at r would have its third position on a line with two old
    inputs. This also covers a tangent with three coincident positions. -/
theorem byr_separate (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (free : BUFree Q e o A B C r)
    (cy : C y) (cz : C z)
    (left : BCuChord Q e o A B r ρ y v i j a c)
    (right : BCuChord Q e o A B r σ z t k l b q)
    (opp : IntrinsicSum Q ρ σ o) (eq : SameRow Q i k) (eq' : SameRow Q j l) : False := by
  have ne := byr_miss w hA hB mask nh closed free cy left
  have ny := byr_live w hA hB mask nh closed free left.1
  obtain ⟨u,_,_,_,g,p,tan,form,pair,law⟩ := byr_tangent w hA hB left.1 ny
  have other : BCuChord Q e o A B r σ i j z t b q := by
    obtain ⟨pr,_,pz,rb,rq,lr,lk,lz,s,n,rk,sz,bb⟩ := byr_turn w right
    exact ⟨pr,left.2.2.1,pz,rb,rq,lr,bcu_at_move w lk am_refl am_refl (am_rev eq)
      (am_rev eq'),lz,s,n,(ag_rows w am_refl (am_rev eq) am_refl).mp rk,sz,bb⟩
  have line := byr_shift w hA hB (byr_exchange w left) tan other opp ne (.inl ne)
    (.inr (.inr ⟨g,p,form,pair,law⟩))
  have cu := closed.2.2 y z u cy cz (byr_rotate w line)
  exact byr_stop w hA hB mask nh closed left.1 free (.inr ⟨u,cu,(bcu_lines w tan).1⟩)

#print axioms byr_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
