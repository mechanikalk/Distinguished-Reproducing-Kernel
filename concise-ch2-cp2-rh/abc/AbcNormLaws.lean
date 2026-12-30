import AbcNormRoot

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- One simultaneous root for the entire norm, with restrictions on
    its prime divisors. In the lift, the two additional factors have
    disjoint support, also disjoint from the starting product. -/
def AbcNormLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ i j k m s x y z, AbcPoint Q e o i j k m s → AbcLegs Q e o i j k x y z →
    TurnRoot Q e o k ∧ ∃ d t u,
      IntrinsicSum Q e e d ∧ IntrinsicSum Q d e t ∧ IntrinsicSum Q t e u ∧
      (¬ CountDvd Q e o d z) ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p z → CongruentCount Q e o u p e) ∧
  (∀ a b c n r d, AbcPoint Q e o a b c n r → IntrinsicSum Q e e d →
    CountDvd Q e o d n ∧ ∀ i j k m s, (¬ CountDvd Q e o d b) →
      AbcRightLift Q e o d a b c n r i j k m s →
      ∃ l x y z u v, IntrinsicSum Q a c l ∧
        am_mul Q e o a a u ∧ am_mul Q e o c c v ∧ IntrinsicSum Q u v z ∧
        AbcLegs Q e o i j k x y z ∧ AbcNewFactors Q e o n r l z s)

theorem abc_norm_laws (w : rw_marked Q e o f M D P) : AbcNormLaws Q e o := by
  constructor
  · intro i j k m s x y z point legs
    have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨d,two⟩ := plus e e
    obtain ⟨t,three⟩ := plus d e
    obtain ⟨u,four⟩ := plus t e
    exact ⟨abc_norm_root w point legs,d,t,u,two,three,four,
      abc_norm_odd w point legs two three four,
      fun _ => abc_norm_prime w point legs two three four⟩
  intro a b c n r d point two
  refine ⟨abc_two_hits w point two,?_⟩
  intro i j k m s odd lift
  obtain ⟨l,x,y,z,u,v,t,R,S,H,q,g,al,bl,ac,dt,aa,cc,uv,legs,out,_⟩ := lift
  exact ⟨l,x,y,z,u,v,al,aa,cc,uv,legs,abc_new_factors w point two odd al bl ac dt out legs⟩

#print axioms AbcNormLaws
#print axioms abc_norm_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
