import BPoInvert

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- For kx and ky with odd numerators, use D=1/(kxy), R=1/(xy).
    Then D(x+y) and D/k clear at odd scales, and R is even. -/
theorem bpo_weights (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hk : Whole Q e o k)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (tx : BPoAt Q e o n k x) (ty : BPoAt Q e o n k y)
    (xy : IntrinsicSum Q x y s) (prod : am_mul Q e o x y r) :
    ∃ p d R a, BPoClear Q e o n p ∧ BPoClear Q e o n d ∧
      BPoClear Q e o n a ∧ am_mul Q e o k p d ∧ am_mul Q e o k d R ∧
      am_mul Q e o R r e ∧ am_mul Q e o d s a := by
  obtain ⟨u,U,cu,ku,Ux⟩ := bpo_invert w prime hk rx tx
  obtain ⟨v,V,cv,kv,Vy⟩ := bpo_invert w prime hk ry ty
  have ru := zr_axis w (bpo_rational w prime cu)
  have rv := zr_axis w (bpo_rational w prime cv)
  obtain ⟨p,uv,_⟩ := am_total w ru v
  obtain ⟨d,uV,_⟩ := am_total w ru V
  have kp := packet_commute w uv kv uV
  obtain ⟨R,UV,_⟩ := am_total w (ad_axis w Ux) V
  have kd := bhc_assoc w ku uV UV
  have Rr := aq_quad w Ux Vy UV prod am_one_left
  have vU := packet_commute w ku (aq_comm w uv rv) kp
  have dx := am_compose w vU Ux (am_one_right w rv)
  have dy := am_compose w uV Vy (am_one_right w ru)
  obtain ⟨a,ds,_⟩ := am_total w (am_closed w uV (ad_axis w Vy)) s
  have cp := bpo_mul w prime cu cv uv
  exact ⟨p,d,R,a,cp,bpo_mul w prime (bpo_whole w prime hk) cp kp,
    bpo_add w prime cv cu (ag_distrib w xy dx dy ds),kp,kd,Rr,ds⟩

#print axioms bpo_weights
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
