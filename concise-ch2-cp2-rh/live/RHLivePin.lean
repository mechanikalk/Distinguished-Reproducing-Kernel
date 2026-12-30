import RHProbeClosure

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


/-- Set k=e and b equal to the blank. The reverse direction of
    the composition equality forces a unique output row at the unit. -/
theorem live_unique (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q) (zero : Origin Q o) (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (law : ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (a u v : X) (au : CrossReading Q e f d e a u)
    (av : CrossReading Q e f d e a v) : Contact.Row Q u v := by
  have ea := au.2.1
  have blank (k : X) : Contact.A Q k o := .inr (fun h => Exists.elim h (fun i g => zero i g.2))
  have ao : CrossReading Q e f e a o a :=
    ⟨ea,blank e,ea,o,a,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
      fun t ft => ⟨fun hit => (echo_quiet sym p ee fe ea ft hit).elim,fun hit => (zero t hit).elim⟩,
      fun _ _ => Iff.rfl⟩
  obtain ⟨eu,_,ev,_,_,_,_,xu,_,xv⟩ := (law e a o a u v ee ao au).mpr av
  exact echo_separate sym p ee eu ev (fun t et => (xu t et).symm.trans (xv t et))

/-- If x meets e and every contact of e also contacts x, then x
    cannot be off its direction. Otherwise moving x by an arbitrary
    live scale and comparing at a common contact fixes that scale.
    This would force every live row to contact itself. -/
theorem live_pin (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q) (ee : Q e e)
    (change : ¬ ∀ a b, Q a b → Q a a) (xe : Q x e)
    (keep : ∀ k, Q k e → Q k x) : ¬ ¬ Contact.Row Q x e := by
  intro no
  apply change
  have thin (i j : X) (ei : Contact.A Q e i) (ij : Q i j) : Contact.Row Q i e := by
    obtain ⟨_,_,pair,move⟩ := echo_move sym p ee ei ij
    obtain ⟨u,xu⟩ := pair.1.1 x
    obtain ⟨w,ew⟩ := pair.2.1.1 e
    have ux := (pair.2.2 xu ew).mp xe
    have ax := frame_direction.mpr (pair.1.aligned xu)
    apply probe_stable sym p ee ei (.inl am_refl)
    intro bad
    have au : Contact.A Q e u := by
      right
      rintro ⟨k,ek,uk⟩
      exact bad (am_rev (echo_pin sym p (repeat_paired.mpr pair) xu move
        (sym _ _ (keep k (sym _ _ ek))) uk))
    have ex := (echo_line sym p ee au ux x).mpr (local_incidence ax)
    exact no (ge_touch (frame_direction.mp ex) ee xe |> am_rev)
  exact fun _ _ => corner_loops sym p ee thin

/-- A joint contact d cannot read blank on any live direction
    which is silent at e. The auxiliary joint test is used only
    under negation. -/
theorem live_detect (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (de : Q d e) (df : Q d f) (miss : ¬ Q e f)
    (kt : Q k t) (quiet : ∀ b, Contact.A Q e b → ¬ Q k b)
    (silent : ∀ b, Contact.A Q k b → ¬ Q d b) : False := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have ke (b : X) (kb : Contact.A Q k b) (eb : Q e b) :=
    echo_quiet sym p kt quiet kb (.inl am_refl) (sym _ _ eb)
  apply echo_off sym p ee ke (.inl am_refl) (.inl am_refl) ee kt
  right
  rintro ⟨l,el,kl⟩
  have rule := law k l quiet (sym _ _ el) (sym _ _ kl)
  have unit := exact_unit zero ke (fun _ kb _ eb => echo_quiet sym p kt quiet kb eb)
    (fun u a b z i j ue az ei => (rule u a b z i j ue az ei).mp)
  have only := live_unique sym p zero ee ke rule
  have ed : Contact.Agree Q k e d :=
    fun b kb => ⟨fun h => (ke b kb h).elim,fun h => (silent b kb h).elim⟩
  apply live_pin sym p ee change de _ (fun row => miss ((row f).mp df))
  intro u ue
  exact sym _ _ ((silence_column sym p zero ee kt probe unit only ee de ed ue u
    (.inl am_refl)).mp (sym _ _ ue))

#print axioms live_unique
#print axioms live_pin
#print axioms live_detect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
