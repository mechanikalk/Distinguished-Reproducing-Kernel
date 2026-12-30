import BYjWeight
import BDsPass
import BQrSingle
import BHCBase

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

/-- A spacing contributes at most once even when its prime divides
    the cofactor. Only *other* prime divisors of d need zero weight. -/
theorem byk_isolate_except (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (coeff : BOData Q e o F) (weight : BYjWeight Q e o F)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hp : CountPrime Q e o p)
    (dp : am_mul Q e o d p n)
    (blank : ∀ q t, CountPrime Q e o q → CountDvd Q e o q d →
      ¬ SameRow Q q p → F q t → SameRow Q t o)
    (pt : F p t) (da : G d a) (ta : am_mul Q e o t a x)
    (read : BDsPass Q e o G F n y) : SameRow Q y x := by
  have hn := count_mul w hd hp.1 dp
  have nn := aq_live w dp nd hp.2.1
  have pd := aq_comm w dp (cd_axis w hp.1)
  have pn := divisor_within w hp.1 nn ⟨d,hd,pd⟩
  have term : BLTerm Q e o G F p n x := ⟨t,a,pt,.inl ⟨d,hd,pd,da⟩,ta⟩
  refine am_rev (bqr_single w (bl_cols w data coeff hn nn) hp.1 hp.2.1 pn term ?_ read)
  rintro q u hq nq _ ne ⟨v,b,qv,qb,vb⟩
  apply (am_zero w vb).mpr
  rcases qb with ⟨m,hm,qm,_⟩|⟨_,bo⟩
  · refine .inl ?_
    rcases (weight q v hq nq qv).2 with ⟨prime,_⟩|vo
    · have qd := (count_euclid w prime hd hp.1 dp ⟨m,hm,qm⟩).resolve_right
        (fun qp => ne (bhc_prime w prime hp qp))
      exact blank q v prime qd ne qv
    exact vo
  exact .inr bo

/-- With all prime divisors of d blank, the scan at d*p returns the
    observed weight at p multiplied by the original reading at d. -/
theorem byk_isolate (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (coeff : BOData Q e o F) (weight : BYjWeight Q e o F)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hp : CountPrime Q e o p)
    (dp : am_mul Q e o d p n)
    (blank : ∀ q t, CountPrime Q e o q → CountDvd Q e o q d → F q t → SameRow Q t o)
    (pt : F p t) (da : G d a) (ta : am_mul Q e o t a x)
    (read : BDsPass Q e o G F n y) : SameRow Q y x :=
  byk_isolate_except w data coeff weight hd nd hp dp
    (fun q u prime qd _ => blank q u prime qd) pt da ta read

#print axioms byk_isolate_except
#print axioms byk_isolate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
