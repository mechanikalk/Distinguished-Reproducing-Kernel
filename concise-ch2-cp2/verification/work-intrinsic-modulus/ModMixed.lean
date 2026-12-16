import ModOrient

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell
open Seed Direction Generation Continuity AreaLaw Cycle
open NativeIncidencePlane (Origin Radial Plus Times)
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open PencilMoves (product_axis zero_axis)
open Concise.FieldModel.PhaseGrowth (SymmetricReturn)
open Probes (Entries)
variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {B : X → X → X} {e f o x y z a b c d r s t u v m w k i j : X}

/-- First exchange the two recovered coordinates, then apply the same
    projective scalar to both. This is a relation on the original points. -/
def TurnExchange (Q : X → X → Prop) (e f t x y : X) :=
  ∃ u, Exchange Q e f x u ∧ ProjectiveScale Q e t u y

/-- Pass the exchange through the turn, with arbitrary representatives. -/
theorem slide (p : Spine Q e f o) (h : Exchange Q e f y v) :
    TurnExchange Q e f t x y ↔ ProjectiveScale Q e t x v := by
  constructor
  · rintro ⟨u,g,s⟩
    exact (exchange_scale p (exchange_reverse g) h t).mp s
  intro s
  obtain ⟨u,g⟩ := exchange_total p x
  exact ⟨u,g,(exchange_scale p g (exchange_reverse h) t).mp s⟩

theorem exchange_operator (law : ReturnsAt K e f o) :
    let Q := Links K
    let A := TurnExchange Q e f t
    PhaseImage Q e t ↔ (∀ x, ∃ y, A x y) ∧
      (∀ a b c d r, A a b → A c d → (K a c r ↔ K b d r)) ∧
      ∀ a b c d r s, A a b → A c d → Projective.pairing Q e b c r →
        Projective.pairing Q e a d s → Plus Q e f r s o := by
  intro Q A
  have p := (Release.geometry law).1
  apply (phase_operator_iff law).trans
  constructor
  · rintro ⟨total,keep,skew⟩
    refine ⟨?_,?_,?_⟩
    · intro a
      obtain ⟨u,h⟩ := exchange_total p a
      obtain ⟨b,s⟩ := total u
      exact ⟨b,u,h,s⟩
    · rintro a b c d r ⟨u,hu,su⟩ ⟨v,hv,sv⟩
      exact (exchange_table law hu hv r).trans (keep u b v d r su sv)
    rintro a b c d r s ⟨u,hu,su⟩ cd bc ad
    obtain ⟨v,hv⟩ := exchange_total p d
    exact skew u b c v r s su ((slide p hv).mp cd) bc ((exchange_pair p hu hv s).mp ad)
  rintro ⟨total,keep,skew⟩
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨y,a⟩ := total x
    obtain ⟨v,h⟩ := exchange_total p y
    exact ⟨v,(slide p h).mp a⟩
  · intro a b c d r ab cd
    obtain ⟨u,hu⟩ := exchange_total p a
    obtain ⟨v,hv⟩ := exchange_total p c
    exact (exchange_table law hu hv r).trans (keep u b v d r
      ⟨a,exchange_reverse hu,ab⟩ ⟨c,exchange_reverse hv,cd⟩)
  intro a b c d r s ab cd bc ad
  obtain ⟨u,hu⟩ := exchange_total p a
  obtain ⟨v,hv⟩ := exchange_total p d
  exact skew u b c v r s ⟨a,exchange_reverse hu,ab⟩ ((slide p (exchange_reverse hv)).mpr cd)
    bc ((exchange_pair p hu hv s).mp ad)

theorem exchange_twice (law : ReturnsAt K e f o) (test : Cycle.OrthogonalOutputs K i j) :
    let A := TurnExchange (Links K) e f i
    (∃ y, A x y ∧ A y z) ↔ IntrinsicSum (Links K) x z o := by
  intro A
  have p := (Release.geometry law).1
  obtain ⟨adj,mul,zero⟩ := (Cycle.output_iff law).mp test
  apply Iff.trans _ (Cycle.twice_iff law adj mul zero)
  constructor
  · rintro ⟨y,xy,v,h,s⟩
    exact ⟨v,(slide p h).mp xy,s⟩
  rintro ⟨v,xv,vz⟩
  obtain ⟨y,h⟩ := exchange_total p v
  exact ⟨y,(slide p (exchange_reverse h)).mpr xv,v,exchange_reverse h,vz⟩

theorem exchange_four (law : ReturnsAt K e f o) (test : Cycle.OrthogonalOutputs K i j) :
    let A := TurnExchange (Links K) e f i
    (∃ b c d, A x b ∧ A b c ∧ A c d ∧ A d z) ↔ SameRow (Links K) x z := by
  intro A
  refine Iff.trans ?_ (negate_square (Release.geometry law).1 x z)
  constructor
  · rintro ⟨b,c,d,h₁,h₂,h₃,h₄⟩
    exact ⟨c,(exchange_twice law test).mp ⟨b,h₁,h₂⟩,(exchange_twice law test).mp ⟨d,h₃,h₄⟩⟩
  rintro ⟨c,l,r⟩
  obtain ⟨b,h₁,h₂⟩ := (exchange_twice law test).mpr l
  obtain ⟨d,h₃,h₄⟩ := (exchange_twice law test).mpr r
  exact ⟨b,c,d,h₁,h₂,h₃,h₄⟩

#print axioms TurnExchange
#print axioms slide
#print axioms exchange_operator
#print axioms exchange_twice
#print axioms exchange_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell
