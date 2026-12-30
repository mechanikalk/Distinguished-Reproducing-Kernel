import BYbRate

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

/-- At r=p²j, adding p³ times the reading at j gives an extra
    copy of the quadratic lower bound after multiplying by p. -/
theorem byb_gain (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hz : Aligned Q e z)
    (pp : am_mul Q e o p p d) (cube : am_mul Q e o p d c)
    (dj : am_mul Q e o d j r) (pe : IntrinsicSum Q p e q)
    (qk : am_mul Q e o q k a) (pz : am_mul Q e o p z b)
    (cy : am_mul Q e o c y u) (xu : IntrinsicSum Q x u t)
    (rr : am_mul Q e o r r m) (jj : am_mul Q e o j j l)
    (km : am_mul Q e o k m g) (kl : am_mul Q e o k l h)
    (zx : am_mul Q e o z x i) (zy : am_mul Q e o z y n)
    (gi : Within Q e o g i) (hn' : Within Q e o h n)
    (am : am_mul Q e o a m s) (bt : am_mul Q e o b t v) : Within Q e o s v := by
  have hd := count_mul w hp hp pp
  obtain ⟨A,hA,dd⟩ := cd_mul w hd hd
  have pc := bhc_assoc w pp cube dd
  have Al := aq_quad w dj dj dd jj rr
  have Ah := packet_commute w kl Al km
  obtain ⟨B,pg,_⟩ := am_total w (cd_axis w hp) g
  obtain ⟨E,pi',_⟩ := am_total w (cd_axis w hp) i
  obtain ⟨J,bu,_⟩ := am_total w (am_closed w pz hz) u
  have An := aq_quad w pz cy pc zy bu
  have bx := am_compose w pz zx pi'
  exact bds_harmonic_add w (be_mono w hp gi pg pi') (be_mono w hA hn' Ah An)
    (ad_right w (an_group w) pe pg am_one_left (bhc_assoc w qk km am))
    (ag_distrib w xu bx bu bt)

#print axioms byb_gain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
