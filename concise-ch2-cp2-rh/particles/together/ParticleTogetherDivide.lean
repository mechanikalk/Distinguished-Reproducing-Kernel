import ParticleTogetherTest

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ : X → X → X → Prop}
variable {e o f r t : X}
variable {F' G' : X → X → Prop}

/-- The two diagonal zeros force the frame rows to contain the
    opposite linear factors. Exchange the frame for the first row
    so that the same quadratic division applies to both. -/
theorem particle_together_divide (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (test : Coupling Q e o t K Φ) (ee : Φ e e o) (ff : Φ f f o) :
    ∃ u v, SectionProduct Q e o G' (fun x c => ap_value Q e o x u c) (Φ e) ∧
      SectionProduct Q e o F' (fun x c => ap_value Q e o x v c) (Φ f) := by
  have rows := ((select Φ).mp test).2
  obtain ⟨v,fv⟩ := particle_factor_divide w kc two three (rows f) ff
  obtain ⟨_,_,_,_,_,_,_,T',kt,lt,ef,fe,_⟩ :=
    particle_primitive_swap w kc lp (particle_primitive_basis w) first second
  obtain ⟨H',ph,pull⟩ := particle_space_pull (particle_power_space w kc lp r) kt lt (rows e)
  obtain ⟨h,fh⟩ := particle_factor_divide w kc two three ph ((pull f e o fe).mpr ee)
  obtain ⟨u,hu⟩ := kt.total h
  refine ⟨u,v,?_,fun x a b c fa vb fc => fv x a b c ((first x a).mp fa) vb fc⟩
  intro x a b c ga ub ec
  obtain ⟨y,yx⟩ := kt.onto x
  have ye := (particle_primitive_move w kc lp kt ef y x yx a).mpr ((second x a).mp ga)
  have yh := (particle_primitive_move w kc lp kt hu y x yx b).mpr ub
  exact fh y a b c ye yh ((pull y x c yx).mpr ec)

#print axioms particle_together_divide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
