import BYeClose
import BYePins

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

/-- Agreement of the coefficients gives agreement of each original
    scan, hence zero error at the two observed prefixes. -/
theorem bye_copy (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ae : SameRow Q A E) (bj : SameRow Q B J)
    (same : BYeClose Q e o (BBHit Q e o f K L A B p) (BBHit Q e o f K L A B p) t k) :
    BYeClose Q e o (BBHit Q e o f K L A B p) (BBHit Q e o f K L E J p) t k := by
  have change : ∀ a, BBHit Q e o f K L A B p a ↔ BBHit Q e o f K L E J p a :=
    fun _ => (bb_hit w kc lc).trans (Iff.trans
      ⟨bgd_coeff_hit w ae bj,bgd_coeff_hit w (am_rev ae) (am_rev bj)⟩ (bb_hit w kc lc).symm)
  obtain ⟨n,a,b,c,d,x,y,u,v,i,j,hn,nt,l,r',l',last,errors⟩ := same
  exact ⟨n,a,b,c,d,x,y,u,v,i,j,hn,nt,l,r',bv_scan l' change,bv_scan last change,errors⟩

/-- The four index sums identify the equation in range. The alternative
    is chosen after both columns and the common tolerance are known. -/
theorem bye_match (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (left : BYeColumn Q e o A B p m x t) (right : BYeColumn Q e o A B p m u s)
    (pins : BGdPins Q e o f K L A B p t s)
    (hk : rc_count Q e o k) (kk : IntrinsicSum Q k k r)
    (rr : IntrinsicSum Q r r l) (lm : Within Q e o l m)
    (er : BGdRange Q e o p E) (jr : BGdRange Q e o p J) :
    (BYeClose Q e o (BBHit Q e o f K L A B p) (BBHit Q e o f K L E J p) t k ∧
     BYeClose Q e o (BBHit Q e o f K L A B p) (BBHit Q e o f K L E J p) s k) ↔
      SameRow Q A E ∧ SameRow Q B J := by
  obtain ⟨_,_,_,_,_,_,_,_,_,seen,also⟩ := pins.2.2.1
  constructor
  · rintro ⟨first,second⟩
    exact pins.2.2.2 E J er jr
      (bye_close w kc lc left.1 seen.2.2.2 kk rr lm first)
      (bye_close w kc lc right.1 also.2.2.2 kk rr lm second)
  rintro ⟨ae,bj⟩
  exact ⟨bye_copy w kc lc ae bj (bye_self w kc lc hA hB hp left.1 hk),
    bye_copy w kc lc ae bj (bye_self w kc lc hA hB hp right.1 hk)⟩

#print axioms bye_copy
#print axioms bye_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
