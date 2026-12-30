import BYdSpan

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

/-- The universal reading of each finite span is exact. -/
theorem byd_span (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) :
    BYdSpan Q e o A B i G s C t ↔ BZkBox Q e o A B C t := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  constructor
  · rintro ⟨r,hr,ar,br,all⟩
    obtain ⟨p,hp,ps,wide⟩ := bce_prime w hs ns hr
    obtain ⟨n,u,z,hn,nn,_,orig,atp,big⟩ := byd_late w hA hB mask nh path hp hr hr
    exact ⟨r,hr,ar,br,(byd_window w hA hB data hi hp hr ar br wide hn nn orig hr atp big C t).mp
      (all p hp ps wide r n u z hr hn nn orig atp big)⟩
  rintro ⟨r,hr,ar,br,read⟩
  refine ⟨r,hr,ar,br,?_⟩
  intro p hp _ wide k n u z hk hn nn orig atp big
  exact (byd_window w hA hB data hi hp hr ar br wide hn nn orig hk atp big C t).mpr read

/-- All positive and negative span tests use the very same layer.
    The length j can be the depth i, or any other length. -/
theorem byd_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) :
    (∃ C, BZkChain Q e o (BYdSpan Q e o A B i G s) j C) ↔ BUIndependent Q e o A B j := by
  have obs := fun C t => byd_span (C:=C) (t:=t) w hA hB mask nh path hs ns
  constructor
  · rintro ⟨T,steps⟩
    obtain ⟨H,chain,_⟩ := bzk_restore w hA hB obs steps
    exact ⟨H,chain⟩
  rintro ⟨H,chain⟩
  obtain ⟨T,steps,_⟩ := bzk_lift w hA hB obs chain
  exact ⟨T,steps⟩

#print axioms byd_span
#print axioms byd_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
