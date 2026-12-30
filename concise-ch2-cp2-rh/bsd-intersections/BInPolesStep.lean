import BInReach

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P T U : X → X → Prop}
variable {e o f n q A B z b y : X} {H : X → Prop}

/-- Keep the original generator x and its predecessor H at every
    adjoining. A pole z in H[x] supplies the new side. The next
    predecessor is still H[x], even when H[z] is smaller. -/
def BInPoles (Q : X → X → Prop) (e o A B n q i : X)
    (C : X → Prop) (F G : X → X → Prop) : Prop :=
  ∀ R : X → (X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop,
    (∀ s, SameRow Q s o → R s (fun _ => False) (fun _ _ => False) (fun _ _ => False)) →
    (∀ s t H I T U x z b y, R s H I T → BUChain Q e o A B s H → BUClosed Q e o A B H →
      IntrinsicSum Q s e t → BULive Q e o A B x → BUFree Q e o A B H x →
      BUPoint Q e o A B z b → BPoAt Q e o n q z → BUSpan Q e o A B H x z →
      BUFree Q e o A B H z → IntrinsicSum Q y b o → BCuDouble Q e o A B z y b T U →
      (∀ a c, U a c → BPoFamily Q e o A B n q a ∧
        (T a c ∨ (BUFree Q e o A B H a ∧ BUSpan Q e o A B H z a ∧ BUSpan Q e o A B H a z))) →
      R t (BUSpan Q e o A B H x) (BVInsert Q I z b) U) → R i C F G

/-- Every corner on the new side recovers the chosen pole over H.
    In particular it is free over H and cannot be an old corner. -/
theorem bin_poles_step (w : rw_marked Q e o f M D P)
    (closed : BUClosed Q e o A B H)
    (poles : BUClosed Q e o A B (BPoFamily Q e o A B n q))
    (inside : ∀ a c, T a c → H a ∧ BPoFamily Q e o A B n q a)
    (pole : BPoFamily Q e o A B n q z) (free : BUFree Q e o A B H z)
    (rule : BCuDouble Q e o A B z y b T U) :
    ∀ a c, U a c → BPoFamily Q e o A B n q a ∧
      (T a c ∨ (BUFree Q e o A B H a ∧ BUSpan Q e o A B H z a ∧ BUSpan Q e o A B H a z)) := by
  intro a c hit
  have side : BUSpan Q e o A B H z a → BUSpan Q e o A B H a z → BUFree Q e o A B H a :=
    fun za az => bu_replace free za (fun ha => free.1 (az H closed (fun _ old => old) ha))
  rcases (rule a c).mp hit with (prior|⟨az,_⟩)|⟨u,v,r,t,_,_,uv,chord,ar,_⟩
  · exact ⟨(inside a c prior).2,.inl prior⟩
  · have za' : BUSpan Q e o A B H z a := fun _ ok _ hz => ok.2.1 z a hz (am_rev az)
    have az' : BUSpan Q e o A B H a z := fun _ ok _ ha => ok.2.1 a z ha az
    exact ⟨poles.2.1 z a pole (am_rev az),.inr ⟨side za' az',za',az'⟩⟩
  obtain ⟨hu,pu⟩ := inside u v uv
  obtain ⟨zr,rz⟩ := bcu_span w hu chord
  have za : BUSpan Q e o A B H z a :=
    fun W ok sub hz => ok.2.1 r a (zr W ok sub hz) (am_rev ar)
  have az : BUSpan Q e o A B H a z :=
    fun W ok sub ha => rz W ok sub (ok.2.1 a r ha ar)
  have pr := poles.2.2 z u r pole pu (bcu_lines w chord).1
  exact ⟨poles.2.1 r a pr (am_rev ar),.inr ⟨side za az,za,az⟩⟩

#print axioms BInPoles
#print axioms bin_poles_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
