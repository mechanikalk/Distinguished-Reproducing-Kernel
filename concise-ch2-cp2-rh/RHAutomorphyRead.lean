import RHPointScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i j q t : X} {sign : Bool}
variable {A B C F U V : X × X} {R : (X × X) → (X × X) → Prop}

/-- Transport all four entries of the signed Gram matrix at their original
    values. The nonzero denominator test and the quotient stay unchanged. -/
theorem preserved_read (law : hs_preserves Q e o sign R) (au : R A U) (bv : R B V) :
    hs_read Q e o sign A.1 A.2 B.1 B.2 q t ↔ hs_read Q e o sign U.1 U.2 V.1 V.2 q t := by
  constructor
  · rintro ⟨a,b,c,d,r,s,aa,bb,ab,ba,rest⟩
    exact ⟨a,b,c,d,r,s,(law au au a).mp aa,(law bv bv b).mp bb,
      (law au bv c).mp ab,(law bv au d).mp ba,rest⟩
  rintro ⟨a,b,c,d,r,s,uu,vv,uv,vu,rest⟩
  exact ⟨a,b,c,d,r,s,(law au au a).mpr uu,(law bv bv b).mpr vv,
    (law au bv c).mpr uv,(law bv au d).mpr vu,rest⟩

/-- The two image lifts may be rescaled independently. Each squared
    norm cancels between numerator and denominator, preserving quadrance
    and spread at the same output names. -/
theorem automorphy_read (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (au : R A U) (bv : R B V)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o)
    (one : hs_smul Q e o i C U) (two : hs_smul Q e o j F V) :
    hs_read Q e o sign A.1 A.2 B.1 B.2 q t ↔ hs_read Q e o sign C.1 C.2 F.1 F.2 q t :=
  (preserved_read law au bv).trans (hs_projective w ni nj one.1 one.2 two.1 two.2).symm

/-- No non-null hypothesis on either point is needed for the domain
    comparison. A missing reading on either side is missing on both. -/
theorem automorphy_domain (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (au : R A U) (bv : R B V)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o)
    (one : hs_smul Q e o i C U) (two : hs_smul Q e o j F V) :
    (∃ q t, hs_read Q e o sign A.1 A.2 B.1 B.2 q t) ↔
      ∃ q t, hs_read Q e o sign C.1 C.2 F.1 F.2 q t := by
  constructor
  · rintro ⟨q,t,h⟩
    exact ⟨q,t,(automorphy_read w law au bv ni nj one two).mp h⟩
  rintro ⟨q,t,h⟩
  exact ⟨q,t,(automorphy_read w law au bv ni nj one two).mpr h⟩

/-- Substitution into a fixed quadrance dependence. For a zonal
    polynomial one would take its evaluation graph as G. No formula
    for that polynomial is required or constructed here. -/
theorem automorphy_substitution (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (au : R A U) (bv : R B V)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o)
    (one : hs_smul Q e o i C U) (two : hs_smul Q e o j F V)
    (G : X → X → Prop) (z : X) :
    (∃ q t, hs_read Q e o sign A.1 A.2 B.1 B.2 q t ∧ G q z) ↔
      ∃ q t, hs_read Q e o sign C.1 C.2 F.1 F.2 q t ∧ G q z := by
  constructor
  · rintro ⟨q,t,h,g⟩
    exact ⟨q,t,(automorphy_read w law au bv ni nj one two).mp h,g⟩
  rintro ⟨q,t,h,g⟩
  exact ⟨q,t,(automorphy_read w law au bv ni nj one two).mpr h,g⟩

#print axioms preserved_read
#print axioms automorphy_read
#print axioms automorphy_domain
#print axioms automorphy_substitution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
