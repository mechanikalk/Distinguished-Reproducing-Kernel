import TraceStages

/-! Restricting the partner matches while keeping both kernel graphs fixed. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f : X}

/-- Union of the chosen matches over the source rows represented in U.
A is a list of incidences in the form of a predicate on names. All names
of one source row contribute to the same choice, even if U contains only
one of them. Multiple names for a witness do not count as extra outputs. -/
def ChosenMatches (Q A : X → X → Prop) (U : X → Prop) (u : X) : Prop :=
  ∃ x y, U x ∧ SameRow Q x y ∧ A y u

/-- The compact alternative is unchanged. The two partner inputs can
come from different source rows. -/
def ChosenOutputs (Q : X → X → Prop) (K L : X → X → X → Prop)
    (A : X → X → Prop) (U : X → Prop) (z : X) : Prop :=
  (∃ x y, U x ∧ U y ∧ K x y z) ∨
  ∃ u v, ChosenMatches Q A U u ∧ ChosenMatches Q A U v ∧ L u v z

/-- A singleton on the row space is the predicate SameRow Q x on names.
The choice may be empty on any sphere. -/
def MatchSingletonTest (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  ∀ A : X → X → Prop,
    (∀ x u, A x u → MatchedRows Q e o K L (SameRow Q x) u) →
    ((∀ U z, ChosenOutputs Q K L A U z ↔ PairedOutputs Q e o K L U z) ↔
     (∀ x z, ChosenOutputs Q K L A (SameRow Q x) z ↔ PairedOutputs Q e o K L (SameRow Q x) z))

theorem thermal_match_singleton_test (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    MatchSingletonTest Q e o K L := by
  intro A sub
  constructor
  · exact fun all x => all (SameRow Q x)
  intro single U z
  have move : ∀ {a b x i}, SameRow Q x a → SameRow Q x b → K a b i → K x x i :=
    fun xa xb h => (kc _ _ _).mpr ((ac_move w (am_rev xa) (am_rev xb) am_refl).1
      ((kc _ _ _).mp h))
  have keep : ∀ {u}, ChosenMatches Q A U u → MatchedRows Q e o K L U u := by
    rintro u ⟨x,y,ux,xy,ay⟩
    obtain ⟨ball,t,i,yt,ki,li⟩ := sub y u ay
    have xt := am_trans xy yt
    exact ⟨ball,x,i,ux,move xt xt ki,li⟩
  constructor
  · rintro (compact|⟨u,v,mu,mv,h⟩)
    · exact .inl compact
    exact .inr ⟨u,v,keep mu,keep mv,h⟩
  rintro (compact|⟨u,v,mu,mv,h⟩)
  · exact .inl compact
  obtain ⟨x,ux,alone⟩ := thermal_partner_singleton w ee lp mu mv h
  have liftChoice : ∀ {r}, ChosenMatches Q A (SameRow Q x) r → ChosenMatches Q A U r := by
    rintro r ⟨a,b,xa,ab,br⟩
    exact ⟨x,b,ux,am_trans xa ab,br⟩
  rcases (single x z).mpr (alone (SameRow Q x) am_refl) with
      ⟨a,b,xa,xb,k⟩|⟨r,s,mr,ms,l⟩
  · exact .inl ⟨x,x,ux,ux,move xa xb k⟩
  exact .inr ⟨r,s,liftChoice mr,liftChoice ms,l⟩

#print axioms thermal_match_singleton_test

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
