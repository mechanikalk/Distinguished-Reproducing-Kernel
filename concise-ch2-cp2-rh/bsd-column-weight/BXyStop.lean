import BXyHarmonic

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

/-- If V ≤ zU, the two estimates m(aU) ≤ 4A and A ≤ 2mdV
    are incompatible with a = 8dz+1 and U positive. -/
theorem bxy_stop (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mn : IntrinsicSum Q m m n)
    (hq : rc_count Q e o q) (hd : rc_count Q e o d) (hz : rc_count Q e o z)
    (dz : am_mul Q e o d z c) (cc : IntrinsicSum Q c c j)
    (qj : am_mul Q e o q j k) (ka : IntrinsicSum Q k e a)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (zu : am_mul Q e o z u y) (vy : Within Q e o v y)
    (au : am_mul Q e o a u b) (mb : am_mul Q e o m b r)
    (qA : am_mul Q e o q A x) (dv : am_mul Q e o d v t) (nt : am_mul Q e o n t l)
    (low : Within Q e o r x) (high : Within Q e o A l) : False := by
  have hc := count_mul w hd hz dz
  have hj := count_add w hc hc cc
  have hk := count_mul w hq hj qj
  have hn := count_add w hm hm mn
  obtain ⟨D',hD,cu⟩ := cd_mul w hc hu
  obtain ⟨J',_,ju⟩ := cd_mul w hj hu
  obtain ⟨K',hK,ku⟩ := cd_mul w hk hu
  obtain ⟨Y',_,mD⟩ := cd_mul w hm hD
  obtain ⟨L',_,nD⟩ := cd_mul w hn hD
  obtain ⟨R',_,mK⟩ := cd_mul w hm hK
  have dy := bhc_assoc w dz zu cu
  have AA := within_trans w high (be_mono w hn (be_mono w hd vy dv dy) nt nD)
  have DD := ad_right w (an_group w) cc cu cu ju
  have mJ : am_mul Q e o m J' L' := by
    obtain ⟨u',mu,_⟩ := am_total w (cd_axis w hm) J'
    exact am_move w mu am_refl am_refl ((an_group w).single (ag_distrib w DD mD mD mu)
      (ad_right w (an_group w) mn mD mD nD))
  have qL := packet_commute w mJ (bhc_assoc w qj ju ku) mK
  have bK := be_order w hm nm (count_mul w (rc_succ hk ka) hu au) hK mb mK
    (within_trans w low (be_mono w hq AA qA qL))
  exact read_no_back w ⟨u,hu,nu,ad_right w (an_group w) ka ku am_one_left au⟩ bK

#print axioms bxy_stop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
