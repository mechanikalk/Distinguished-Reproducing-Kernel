import BYoBound
import BGrScale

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

/-- The existing square comparison gives a power of p between n and p²n. -/
theorem byp_cover (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (pp : am_mul Q e o p p q) (qn : am_mul Q e o q n l) :
    ∃ i a, rpow_at Q e o p i a ∧ Within Q e o n a ∧ Within Q e o a l := by
  obtain ⟨i,d,r,u,v,a,pow,_,_,dd,er,un,px,vu,na⟩ :=
    bgr_scale w hp.1 hp.2.1 hp.2.2.1 (count_one w) (am_one_live w) hn (be_pos w hn nn)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,ii⟩ := plus i i
  obtain ⟨k,jk⟩ := plus j e
  obtain ⟨s,ks⟩ := plus k e
  have ru := am_congr w am_one_left er am_refl am_refl
  have jj := rpow_add w pow pow ii (am_move w dd am_refl am_refl ru)
  obtain ⟨b,_,pu⟩ := cd_mul w hp.1 (bmo_count w hp.1 jj)
  have qu := am_move w vu (am_congr w px pp am_refl am_refl) am_refl am_refl
  exact ⟨s,a,rpow_succ (rpow_succ jj jk pu) ks (bhc_assoc w pp pu qu),na,
    be_mono w (count_mul w hp.1 hp.1 pp) un qu qn⟩

/-- One fixed prime, every starting point n, and every k with k² ≤ n.
    The multiplier is fixed before n and k. -/
def BYpBand (Q : X → X → Prop) (e o p : X) (G : X → X → Prop) : Prop :=
  ∃ r, rc_count Q e o r ∧ ∀ n k m, rc_count Q e o n → ¬ SameRow Q n o →
    rc_count Q e o k → am_mul Q e o k k m → Within Q e o m n →
    ∃ i a l x, rpow_at Q e o p i a ∧ Within Q e o n a ∧ am_mul Q e o r n l ∧
      Within Q e o a l ∧ G a x ∧ ¬ Box Q e o x k

#print axioms byp_cover
#print axioms BYpBand
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
