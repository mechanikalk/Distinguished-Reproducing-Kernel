import BQrRank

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

/-- The span and marked pairs are fixed before the prime varies.
    The returned square alone determines which primes to examine. -/
theorem bqr_marks (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BUIndependent Q e o A B i ↔
      ∃ C H b, rc_count Q e o b ∧
        ∀ r z p x, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
          CountPrime Q e o p → ¬ Within Q e o p r → Within Q e o p z →
          BLWeight Q e o G p x →
          ¬ CountDvd Q e o p h ∧
          ∃ m a s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
            CountRead Q e o (BVLeft Q e o A B p H) m a s ∧ SameRow Q a x := by
  refine (bqr_rank w sol ee kc lc hA hB mask nh path).trans ?_
  constructor
  · rintro ⟨C,H,b,hb,all⟩
    refine ⟨C,H,b,hb,?_⟩
    intro r z p x hr br rr hp large pz wx
    obtain ⟨t,_,_,cover,only⟩ := bqr_cover w hr
    exact all r z t p x hr br rr cover hp.1 hp.2.1 pz
      ((bqr_test_prime w cover only hp).mpr large) wx
  rintro ⟨C,H,b,hb,all⟩
  refine ⟨C,H,b,hb,?_⟩
  intro r z t p x hr br rr cover hp np pz hit wx
  have prime := bqr_prime w hr rr cover hp np pz hit
  exact all r z p x hr br rr prime
    (fun pr => hit.1 p prime (cd_self w hp) (cover p hp np pr)) pz wx

#print axioms bqr_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
