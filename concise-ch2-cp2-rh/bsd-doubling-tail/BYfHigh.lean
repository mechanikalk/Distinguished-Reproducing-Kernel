import BDsSwing
import BMoPow
import BCdBound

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

/-- An actual reading at a smaller endpoint. The integer p is obtained
    by doubling the unit j times. We keep the two neighbours of the
    quotient in the same comparison, including the first nonempty one. -/
def BYfHigh (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (r n k c : X) : Prop :=
  ∃ i a v d j p l u b z g h x y,
    rc_count Q e o i ∧ ¬ SameRow Q i o ∧ am_mul Q e o r i a ∧ Within Q e o a n ∧
    BOTotal Q e o F i v ∧ IntrinsicSum Q e e d ∧ rpow_at Q e o d j p ∧
    IntrinsicSum Q j d l ∧ IntrinsicSum Q l e u ∧
    IntrinsicSum Q p p b ∧ Within Q e o i b ∧
    (∃ q, IntrinsicSum Q i e q ∧ Within Q e o p q) ∧
    am_mul Q e o l k z ∧ am_mul Q e o u z g ∧ am_mul Q e o c p h ∧
    am_mul Q e o g v x ∧ am_mul Q e o h i y ∧ Smaller Q e o y x

/-- A spacing m with mp ≤ n has quotient at least p. -/
theorem byf_floor (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hp : rc_count Q e o p)
    (mp : am_mul Q e o m p a) (an' : Within Q e o a n)
    (div : CountDivision Q e o m n q d) : Within Q e o p q := by
  obtain ⟨hq,_,⟨b,hb,nb,db⟩,z,mq,zd⟩ := div
  rcases bds_bound w (.inl hp) hq with ⟨s,hs,ns,qs⟩|pq
  · obtain ⟨u,_,ms⟩ := cd_mul w hm hs
    obtain ⟨v,zm⟩ := (an_group w).reversible.toProbeSum.total z m
    have mu := be_mono w hm (be_pos w hs ns) (am_one_right w (cd_axis w hm)) ms
    have va := bds_harmonic_add w (bo_inside (x:=z) w) mu zm (ag_distrib w qs mq ms mp)
    exact (read_no_back w (show Smaller Q e o n v from
      ⟨b,hb,nb,defect_assoc w zd db zm⟩) (within_trans w va an')).elim
  exact pq

#print axioms BYfHigh
#print axioms byf_floor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
