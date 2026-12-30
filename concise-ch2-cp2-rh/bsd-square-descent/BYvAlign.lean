import BYvThree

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

/-- Use the very next multiple of d. All offsets through d then
    belong to the original run of length twice the root. -/
theorem byv_align (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dr : Within Q e o d r) (rr : IntrinsicSum Q r r l)
    (run : ∀ j t, rc_count Q e o j → Within Q e o j l →
      IntrinsicSum Q n j t → BYvThree Q e o G m t) :
    ∃ a, rc_count Q e o a ∧ CountDvd Q e o d a ∧ Smaller Q e o n a ∧
      (∃ b, rc_count Q e o b ∧ Within Q e o b d ∧ IntrinsicSum Q n b a) ∧
      ∀ i t, rc_count Q e o i → Within Q e o i d → IntrinsicSum Q a i t →
        BYvThree Q e o G m t := by
  obtain ⟨q,p,u,b,hq,dq,pu,hu,hb,ub,nb⟩ := count_remainder w hn hd nd
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨g,qg⟩ := plus q e
  obtain ⟨a,ha,dg⟩ := cd_mul w hd (rc_succ hq qg)
  have na := defect_assoc w pu ub (ag_distrib w qg dq (am_one_right w (cd_axis w hd)) dg)
  have bd : Within Q e o b d := ⟨u,hu,an_swap w ub⟩
  refine ⟨a,ha,⟨g,rc_succ hq qg,dg⟩,⟨b,hb,nb,na⟩,⟨b,hb,bd,na⟩,?_⟩
  intro i t hi id' ai
  obtain ⟨j,bi⟩ := plus b i
  exact run j t (count_add w hb hi bi)
    (bds_harmonic_add w (within_trans w bd dr) (within_trans w id' dr) bi rr)
    (az_rotate w na bi ai)

/-- One run works for all spacings at once. A spacing may be chosen
    after the endpoint and may itself be a product of prime powers. -/
def BYvReturnRun (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ b, rc_count Q e o b ∧ ∀ c s N, rc_count Q e o c → ¬ SameRow Q c o →
      Within Q e o b c → IntrinsicSum Q c e s → am_mul Q e o c s N →
      ∃ n r l, rc_count Q e o n ∧ Smaller Q e o c n ∧ Within Q e o n N ∧
        BWnRoot Q e o n r ∧ IntrinsicSum Q r r l ∧
        (∀ j t, rc_count Q e o j → Within Q e o j l →
          IntrinsicSum Q n j t → BYvThree Q e o G m t) ∧
        ∀ d, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o d r →
          ∃ a, rc_count Q e o a ∧ CountDvd Q e o d a ∧ Smaller Q e o n a ∧
            (∃ b, rc_count Q e o b ∧ Within Q e o b d ∧ IntrinsicSum Q n b a) ∧
            ∀ i t, rc_count Q e o i → Within Q e o i d → IntrinsicSum Q a i t →
              BYvThree Q e o G m t

#print axioms byv_align
#print axioms BYvReturnRun
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
