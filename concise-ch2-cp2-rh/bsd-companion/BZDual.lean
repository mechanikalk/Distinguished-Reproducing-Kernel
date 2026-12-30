import BZDelta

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


variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- The measured sum and signed difference of two rational distances.
    No curve or trace is used in this test. -/
def BZLift (Q : X → X → Prop) (e o A J V B : X) : Prop :=
  ∃ m R S b H, ZRational Q e o m ∧ ZRational Q e o R ∧ ZRational Q e o S ∧
    am_mul Q e o m m V ∧ IntrinsicSum Q R S H ∧ IntrinsicSum Q V A H ∧
    am_mul Q e o R S J ∧ IntrinsicSum Q S b R ∧ am_mul Q e o m b B

/-- Rational points with B² = V ((V + A)² − 4J). This test asks for
    neither a slope nor a pair of distances. -/
def BZDual (Q : X → X → Prop) (e o A J V B : X) : Prop :=
  ZRational Q e o V ∧ ZRational Q e o B ∧ ∃ s h g, IntrinsicSum Q V A s ∧
    BZDelta Q e o J s h ∧ am_mul Q e o V h g ∧ am_mul Q e o B B g

/-- When V is live, a rational square root is sufficient to recover
    the missing difference. Halving recovers the distances. -/
theorem bz_lift (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e n)
    (hA : ZRational Q e o A) (nv : ¬ SameRow Q V o) :
    BZLift Q e o A J V B ↔ BZDual Q e o A J V B ∧ BPSquare Q e o V := by
  constructor
  · rintro ⟨m,R,S,b,H,hm,hR,hS,mm,rs,va,prod,sb,mb⟩
    have hb := zr_sub w hR hS sb
    have hv := zr_mul w hm hm mm
    obtain ⟨h,bb,_⟩ := am_total w (zr_axis w hb) b
    obtain ⟨g,vh,_⟩ := am_total w (zr_axis w hv) h
    have delta := (bz_delta w two (zr_axis w hR) (zr_axis w hS) rs sb bb).mpr prod
    exact ⟨⟨hv,zr_mul w hm hb mb,H,h,g,va,delta,vh,aq_quad w mm bb mb mb vh⟩,m,hm,mm⟩
  rintro ⟨⟨hv,hB,H,h,g,va,delta,vh,BB⟩,m,hm,mm⟩
  have nm : ¬ SameRow Q m o := fun mo => nv ((am_zero w mm).mpr (.inl mo))
  obtain ⟨b,mb⟩ := by_div w (zr_axis w hm) nm B
  have hb := bp_div w hm hB nm mb
  obtain ⟨a,ba,_⟩ := am_total w (zr_axis w hb) b
  obtain ⟨z,vz,_⟩ := am_total w (zr_axis w hv) a
  have eq := am_congr w (aq_quad w mm ba mb mb vz) BB am_refl am_refl
  have bb := am_move w ba am_refl am_refl ((am_cancel w nv vz vh).mpr eq)
  obtain ⟨R,S,hR,hS,rs,sb⟩ := bz_halves w two (zr_add w hv hA va) hb
  exact ⟨m,R,S,b,H,hm,hR,hS,mm,rs,va,
    (bz_delta w two (zr_axis w hR) (zr_axis w hS) rs sb bb).mp delta,sb,mb⟩

#print axioms BZLift
#print axioms BZDual
#print axioms bz_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
