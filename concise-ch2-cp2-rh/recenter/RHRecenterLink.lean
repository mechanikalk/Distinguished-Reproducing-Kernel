import RHTransitClosure


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Test ordered pairs by all predicates invariant under joint
    projection at every self-contacting mark. No mark is an argument. -/
def PairLink (Q : X → X → Prop) (x y u v : X) : Prop :=
  ∀ B : X → X → Prop,
    (∀ e, Q e e → ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
      ∀ k r s a b, Q k e → Contact.Agree Q f r s →
        Contact.A Q e a → Contact.A Q e b →
        Contact.Agree Q k r a → Contact.Agree Q k s b → (B r s ↔ B a b)) →
    (B x y ↔ B u v)

theorem recenter_self : PairLink Q x y x y :=
  fun _ _ => Iff.rfl

theorem recenter_rev (h : PairLink Q x y u v) : PairLink Q u v x y :=
  fun B good => (h B good).symm

theorem recenter_join (h : PairLink Q x y u v) (g : PairLink Q u v i j) :
    PairLink Q x y i j :=
  fun B good => (h B good).trans (g B good)

theorem recenter_local (ee : Q e e) (h : ProjectionLink Q e x y u v) :
    PairLink Q x y u v :=
  fun B good => h B (good e ee)

/-- Return of contacts entails row cancellation at any common start.
    This needs neither cell return nor geometry. -/
theorem recenter_cancel (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t)
    (h : PairLink Q x y x z) : Contact.Row Q y z := by
  intro t
  constructor
  · intro yt
    obtain ⟨o,a,u,zero,left,right,ut⟩ := (ret x y t).mp yt
    exact (ret x z t).mpr ⟨o,a,u,zero,recenter_join (recenter_rev h) left,right,ut⟩
  intro zt
  obtain ⟨o,a,u,zero,left,right,ut⟩ := (ret x z t).mp zt
  exact (ret x y t).mpr ⟨o,a,u,zero,recenter_join h left,right,ut⟩

/-- Conversely one link to a blank endpoint per positive entry
    and row cancellation reconstruct the table. -/
theorem recenter_split :
    (∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ↔
    (∀ x y t, Q y t → ∃ o a, Origin Q o ∧ PairLink Q x y a o) ∧
    ∀ x y z, PairLink Q x y x z → Contact.Row Q y z := by
  constructor
  · intro ret
    refine ⟨?_,fun x y z => recenter_cancel ret⟩
    intro x y t yt
    obtain ⟨o,a,_,zero,left,_⟩ := (ret x y t).mp yt
    exact ⟨o,a,zero,left⟩
  rintro ⟨all,one⟩ x y t
  constructor
  · intro yt
    obtain ⟨o,a,zero,left⟩ := all x y t yt
    exact ⟨o,a,y,zero,left,recenter_rev left,yt⟩
  rintro ⟨_,_,_,_,l,r,hit⟩
  exact (one _ _ _ (recenter_join l r) t).mpr hit

#print axioms PairLink
#print axioms recenter_self
#print axioms recenter_rev
#print axioms recenter_join
#print axioms recenter_local
#print axioms recenter_cancel
#print axioms recenter_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
