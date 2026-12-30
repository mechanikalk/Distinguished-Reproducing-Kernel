import BPoWeights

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

/-- The square of R m b is the product of D m² and (kR)b².
    Both factors clear away from two if kz is even at an odd scale. -/
theorem bpo_cross (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hk : Whole Q e o k) (hB : Whole Q e o B)
    (cp : BPoClear Q e o n p) (cd : BPoClear Q e o n d)
    (ca : BPoClear Q e o n a) (cz : BPoClear Q e o n Z)
    (kp : am_mul Q e o k p d) (kd : am_mul Q e o k d R)
    (Rr : am_mul Q e o R r e) (ds : am_mul Q e o d s a)
    (kz : am_mul Q e o k z Z)
    (rm : ZRational Q e o m) (rb : ZRational Q e o b)
    (sum : IntrinsicSum Q s z t) (mm : am_mul Q e o m m t)
    (rz : am_mul Q e o r z i) (bb : am_mul Q e o b b j)
    (iB : IntrinsicSum Q i B j) (mb : am_mul Q e o m b v)
    (Rv : am_mul Q e o R v g) : BPoClear Q e o n g := by
  have ck := bpo_whole w prime hk
  have cR := bpo_mul w prime ck cd kd
  have rp := zr_axis w (bpo_rational w prime cp)
  have rk := ad_axis w kd
  have rd := ad_axis w ds
  obtain ⟨l,pZ,_⟩ := am_total w rp Z
  have dz := am_compose w (aq_comm w kp rp) kz pZ
  obtain ⟨T,dt,_⟩ := am_total w rd t
  have cT := bpo_add w prime ca (bpo_mul w prime cp cz pZ) (ag_distrib w sum ds dz dt)
  obtain ⟨L,kR,_⟩ := am_total w rk R
  have cL := bpo_mul w prime ck cR kR
  have rL := am_closed w kR (ad_axis w Rr)
  obtain ⟨H,LB,_⟩ := am_total w rL B
  obtain ⟨J,Lj,_⟩ := am_total w rL j
  have Li := am_compose w kR (bhc_assoc w Rr rz am_one_left) kz
  have cJ := bpo_add w prime cz (bpo_mul w prime cL (bpo_whole w prime hB) LB)
    (ag_distrib w iB Li LB Lj)
  obtain ⟨W,TJ,_⟩ := am_total w (am_closed w dt (am_closed w mm (ad_axis w mm))) J
  obtain ⟨U,RR,_⟩ := am_total w (ad_axis w Rr) R
  obtain ⟨V,tj,_⟩ := am_total w (am_closed w mm (ad_axis w mm)) j
  have dL := bhc_assoc w (aq_comm w kd rd) kR RR
  have gg := rr_square_product w RR (rr_square_product w mm bb mb tj) Rv
    (aq_quad w dt Lj dL tj TJ)
  exact bpo_square w prime (zr_mul w (bpo_rational w prime cR) (zr_mul w rm rb mb) Rv)
    gg (bpo_mul w prime cT cJ TJ)

#print axioms bpo_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
