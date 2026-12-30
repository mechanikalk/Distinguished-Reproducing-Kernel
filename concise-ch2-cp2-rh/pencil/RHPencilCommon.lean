import RHOverlapSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- The unit covering a row with a contact has exactly its direction. -/
theorem pencil_cover (xt : Q x t) :
    ∃ g, Q g g ∧ ∀ a, Contact.A Q g a ↔ Contact.A Q x a := by
  obtain ⟨g,_,_,gg,gx,_⟩ := bare_cover bare xt
  obtain ⟨_,_,m,step⟩ := overlap_reach live (bare_symmetric bare) gg gx xt
  exact ⟨g,gg,fun a => ⟨fun ga => local_incidence ((m.1.2.2 step a).mp
    (local_incidence ga)),fun xa => local_incidence ((m.1.2.2 step a).mpr
    (local_incidence xa))⟩⟩

/-- Points on the target axis are silent in the transverse direction. -/
theorem pencil_quiet (ee : Q e e) (back : ∀ a, Contact.A Q f a → ¬ Q e a)
    (ex : Contact.A Q e x) : ∀ a, Contact.A Q f a → ¬ Q x a := by
  intro a fa xa
  obtain ⟨_,_,m,step⟩ := overlap_reach live (bare_symmetric bare) ee ex xa
  obtain ⟨b,ba⟩ := m.2.1.2.1 a
  exact back b ((m.2.1.2.2 ba f).mpr fa) ((m.2.2 step ba).mpr xa)

/-- A direction of agreement exists when one point has a contact. -/
theorem pencil_common (x y t : X) (yt : Q y t) :
    ∃ k, Q k k ∧ Contact.Agree Q k x y := by
  obtain ⟨o,d,_,zero,link,_⟩ := (bare x y t).mp yt
  let B := fun r s => Origin Q s ∨ ∃ k, Q k k ∧ Contact.Agree Q k r s
  have eq : B x y ↔ B d o := by
    apply link
    intro g gg f i fi _ _ r s a b _ rs ga gb _ _
    constructor
    · intro _
      obtain ⟨v,vv,_,back⟩ := overlap_perpendicular bare live gg
      exact .inr ⟨v,vv,fun c vc =>
        ⟨fun ac => (pencil_quiet bare live gg back ga c vc ac).elim,
         fun bc => (pencil_quiet bare live gg back gb c vc bc).elim⟩⟩
    intro _
    obtain ⟨j,jj,dir⟩ := pencil_cover bare live fi
    exact .inr ⟨j,jj,fun c jc => rs c ((dir c).mp jc)⟩
  exact (eq.mpr (.inl zero)).resolve_left (fun z => z t yt)

/-- Silence in any direction missed by a given unit has the same
    meaning. The shared-contact implication is independent of the axis. -/
theorem pencil_transfer (ee : Q e e) (ff : Q f f) (kk : Q k k)
    (ef : ∀ a, Contact.A Q f a → ¬ Q e a)
    (ek : ∀ a, Contact.A Q k a → ¬ Q e a)
    (xk : ∀ a, Contact.A Q k a → ¬ Q x a) :
    ∀ a, Contact.A Q f a → ¬ Q x a :=
  (overlap_silence bare live ff ee ef x).mp ((overlap_silence bare live kk ee ek x).mpr xk)

/-- Check just one row e at the direction of agreement of x and e.
    Either this gives a contact of x, or x misses the polar of e. -/
theorem pencil_detect (ee : Q e e) (ff : Q f f)
    (back : ∀ a, Contact.A Q f a → ¬ Q e a) (test : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a)
    (x : X) : (∀ a, Contact.A Q f a → ¬ Q x a) ∨ ∃ t, Q x t := by
  obtain ⟨k,kk,agree⟩ := pencil_common bare live x e e ee
  rcases test k kk with silent|⟨a,ka,ea⟩
  · exact .inl (pencil_transfer bare live ee ff kk back silent
      (fun a ka xa => silent a ka ((agree a ka).mp xa)))
  exact .inr ⟨a,(agree a ka).mpr ea⟩

/-- Two perpendicular reference rows detect every nonempty row. -/
theorem pencil_support (ee : Q e e) (ff : Q f f)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a)
    (back : ∀ a, Contact.A Q f a → ¬ Q e a)
    (left : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a)
    (right : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q f a) ∨ ∃ a, Contact.A Q k a ∧ Q f a)
    (x : X) : Origin Q x ∨ ∃ t, Q x t := by
  rcases pencil_detect bare live ee ff back left x with xf|hit
  · rcases pencil_detect bare live ff ee off right x with xe|hit
    · exact .inl (bare_transverse_blank bare ee ff off xe xf)
    exact .inr hit
  exact .inr hit

#print axioms pencil_cover
#print axioms pencil_quiet
#print axioms pencil_common
#print axioms pencil_transfer
#print axioms pencil_detect
#print axioms pencil_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
