import BSimMeet
import BSimOrd
import BLfNull
import BCePole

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

/-- Descend before imposing poles. Their common witness still cannot
    recover the original position. Including the prime two excludes
    a whole ordinate even when d is the unit. -/
theorem byk_pole (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (old : BUClosed Q e o A B C) (live : BULive Q e o A B x)
    (free : BUFree Q e o A B C x) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ z v, BUPoint Q e o A B z v ∧ ¬ Whole Q e o v ∧ BUSpan Q e o A B C x z ∧
      BUFree Q e o A B C z ∧ ¬ BUSpan Q e o A B C z x ∧
      ∀ q a, CountPrime Q e o q → CountDvd Q e o q d → ¬ BVCell Q e o q z v a := by
  obtain ⟨y,xy,miss,no⟩ := free.2 x bu_seed free.1
  have atY := (bu_span w old live).1 y xy
  obtain ⟨n,_,prime,_⟩ := ((bu_mask w hA hB).2 h mask).2.1
  obtain ⟨t,ht,prod⟩ := cd_mul w prime.1 hd
  obtain ⟨z,⟨v,pt⟩,poles,yz,fz⟩ :=
    bsim_meet w hA hB mask nh old ht (aq_live w prod prime.2.1 nd)
      y atY (bu_replace free xy miss)
  have pole := poles n prime ⟨d,hd,prod⟩
  have nv : ¬ Whole Q e o v :=
    fun hv => bsim_pole w prime hA hB pt pole (bpo_whole w prime hv)
  refine ⟨z,v,pt,nv,bu_nested xy yz,fz,fun zx => no (bu_nested yz zx),?_⟩
  rintro q a hq qd ⟨u,b,⟨l,le,div⟩,_,_,zu,_⟩
  have qt := cd_trans w qd ⟨n,prime.1,aq_comm w prod (cd_axis w hd)⟩
  exact bce_disjoint w hq (blf_clear w hq div.2.1 zu) (poles q hq qt)

#print axioms byk_pole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
