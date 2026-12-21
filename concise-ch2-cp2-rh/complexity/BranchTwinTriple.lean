import BranchMatchReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Any contact extends to three row-distinct contacts of the same point. -/
theorem branch_twin_triple (w : rw_marked Q e o f M D P) (ee : Q e e) :
    ∀ x t, Q x t → ∃ u v, Q x u ∧ Q x v ∧
      ¬ SameRow Q t u ∧ ¬ SameRow Q t v ∧ ¬ SameRow Q u v := by
  intro x t xt
  obtain ⟨u,xu,apart⟩ := branch_second w ee xt
  have g := an_group w
  have sum := g.reversible.toProbeSum
  obtain ⟨d,td⟩ := g.reversible.onto t u
  obtain ⟨v,ud⟩ := sum.total u d
  have tx := (branch_entry w ee t x).mp (w.1 _ _ xt)
  have ux := (branch_entry w ee u x).mp (w.1 _ _ xu)
  have dx := (branch_difference w td tx).mp ux
  have vx := (branch_difference w ud ux).mpr dx
  refine ⟨u,v,xu,w.1 _ _ ((branch_entry w ee v x).mpr vx),apart,?_,?_⟩
  · intro tv
    obtain ⟨b,dd⟩ := sum.total d d
    obtain ⟨y,tb⟩ := sum.total t b
    have zero := (sum.zero (ra_origin w) t).2
    have bo := g.cancel tb zero (am_rev (am_trans tv (g.assoc td dd ud tb)))
    have dz := (an_fixed w ((ag_rows w am_refl am_refl bo).mp dd)).mp am_refl
    exact apart (g.single zero ((ag_rows w am_refl dz am_refl).mp td))
  intro uv
  exact apart (g.cancel (an_swap w td) (an_swap w ud) uv)

#print axioms branch_twin_triple
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
