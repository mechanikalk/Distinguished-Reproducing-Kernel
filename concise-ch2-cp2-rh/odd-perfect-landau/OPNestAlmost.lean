import OPNestSharp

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

/-- First fix H marks. Every collection of fewer than H nonunit
    divisor rows misses a residual, even allowing composite divisors.
    Each residual already has H distinct witnesses. -/
theorem op_nest_almost {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hb : rc_count Q e o b) (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o) :
    ∃ S v, OPRowProduct Q e o S H v ∧ (∀ p, S p → ∃ q, OPNestEcho Q e o d b H p q) ∧
      ∀ k, Smaller Q e o k H → OPNestAvoid Q e o d b S k := by
  obtain ⟨S,v,prod,all,apart⟩ := op_nest_gather w two three four hb hH nH
  have pick : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q := by
    intro p sp
    obtain ⟨q,rd⟩ := all p sp
    exact ⟨q,rd.1⟩
  exact ⟨S,v,prod,all,(op_nest_sharp w two prod pick).mpr (.inr apart)⟩

#print axioms op_nest_almost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
