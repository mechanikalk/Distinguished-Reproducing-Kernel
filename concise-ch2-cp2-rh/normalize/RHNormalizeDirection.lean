import RHNormalizeRebase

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Normalizing a live reference against itself gives an intrinsic
    contact on its own direction, unique as a row. -/
theorem normalize_target (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (kt : Q k t) : ∃ v, Q k v ∧ (∀ i, Contact.A Q i k ↔ Contact.A Q i v) ∧
    ∀ w, Contact.A Q k w → Q k w → Contact.Row Q v w := by
  obtain ⟨a,v,av,hit,h,ka⟩ := p k k (.inl (fun _ => Iff.rfl)) ⟨t,kt⟩ ⟨t,kt⟩
  have step := normalize_second sym h ka av kt
  have change (i : X) := (ka.1 i).trans (step.1 i)
  exact ⟨v,hit,change,fun w kw hw =>
    ge_touch (frame_direction.mp (local_incidence ((change w).mp (local_incidence kw))))
      (sym _ _ hit) (sym _ _ hw)⟩

/-- Apply the rule once on a live pair. The output is automatically
    normalized to the unique target, with identical direction tests
    on every point of the route. The converse reads the route back. -/
theorem normalize_direction (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (kt : Q k t) (xs : Q x s) :
    Contact.A Q k x ↔ ∃ a v, Contact.A Q k v ∧ Q k v ∧ KeepsShared Q a v ∧
      ContactPath Q a v x a ∧ ContactPath Q a v a v ∧
      ∀ i, Contact.A Q i k ↔ Contact.A Q i x := by
  constructor
  · intro kx
    obtain ⟨u,_,same,only⟩ := normalize_target sym p kt
    obtain ⟨a,v,av,hit,h,xa⟩ := p k x kx ⟨t,kt⟩ ⟨s,xs⟩
    have step := normalize_second sym h xa av xs
    have kv := (step.1 k).mp ((xa.1 k).mp kx)
    have row := only v kv hit
    have uv (i : X) : Contact.A Q i u ↔ Contact.A Q i v :=
      ⟨fun g => frame_direction.mpr (am_along (frame_direction.mp g) row),
       fun g => frame_direction.mpr (am_along (frame_direction.mp g) (am_rev row))⟩
    exact ⟨a,v,kv,hit,h,xa,step,fun i =>
      ((same i).trans (uv i)).trans ((xa.1 i).trans (step.1 i)).symm⟩
  rintro ⟨_,_,kv,_,_,xa,av,_⟩
  exact (xa.1 k).mpr ((av.1 k).mpr kv)

/-- The boxed point law follows for all names, including blanks.
    No choice of unit, second direction, step or turn is used. -/
theorem normalize_point (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  intro k x
  refine ⟨fun r => ⟨.inl r,fun t _ => r t⟩,?_⟩
  rintro ⟨row|apart,same⟩
  · exact row
  have z : Origin Q k := by
    intro t kt
    obtain ⟨v,kv,dir,_⟩ := normalize_target sym p kt
    have along := (dir k).mp (.inl (fun _ => Iff.rfl))
    exact apart ⟨v,kv,(same v along).mpr kv⟩
  exact fun t => same t (.inr (fun ⟨i,ki,_⟩ => z i ki))

theorem normalize_fixed (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q) :
    ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k :=
  cancel_fixed (normalize_point sym p)

#print axioms normalize_target
#print axioms normalize_direction
#print axioms normalize_point
#print axioms normalize_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
