import RHLiveCancel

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


/-- If a live point is silent at both e and k, then k lies
    on e. This covers the case where normalization at e fails. -/
theorem live_common (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q) (ee : Q e e) (fs : Q f s)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (kt : Q k t) (ix : Q i x)
    (fi : Contact.A Q f i)
    (ki : ∀ a, Contact.A Q k a → ¬ Q i a)
    (kj : ∀ a, Contact.A Q k a → ¬ Q j a) : Contact.A Q i j := by
  have dir := echo_line sym p fs fi ix
  have ek := (perp k).1.mpr (fun a fa ka =>
    echo_quiet sym p ix ki ((dir a).mp fa) (.inl am_refl) (sym _ _ ka))
  exact (dir j).mp ((perp j).2.mpr
    (fun a ea => kj a ((echo_line sym p ee ek kt a).mp ea)))

/-- All live points silent at a given k are on one direction.
    The two normalizations use actual contact witnesses. -/
theorem live_direction (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (kt : Q k t)
    (ki : ∀ a, Contact.A Q k a → ¬ Q i a)
    (kj : ∀ a, Contact.A Q k a → ¬ Q j a) : Contact.A Q i j := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have fs := sym _ _ df
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    echo_quiet sym p fs quiet fb (.inl am_refl) (sym _ _ eb)
  have perp := silence_perp r zero ee fs fe probe both
  have cover := silence_cover sym p ee probe (fun x => (perp x).2)
  rcases echo_cases sym p ee i with blank|⟨a,ia⟩
  · exact .inr (fun h => Exists.elim h (fun b g => blank b g.1))
  rcases echo_cases sym p ee j with blank|⟨b,jb⟩
  · exact .inr (fun h => Exists.elim h (fun c g => blank c g.2))
  rcases cover k with fk|⟨l,le,lk⟩
  · have dir := echo_line sym p fs fk kt
    have ei := (perp i).1.mpr (fun u fu => ki u ((dir u).mp fu))
    have ej := (perp j).1.mpr (fun u fu => kj u ((dir u).mp fu))
    exact (echo_line sym p ee ei ia j).mp ej
  rcases cover i with fi|⟨x,xe,xi⟩
  · exact live_common sym p ee fs perp kt ia fi ki kj
  rcases cover j with fj|⟨y,ye,yj⟩
  · exact local_incidence (live_common sym p ee fs perp kt jb fj kj ki)
  have dir := echo_line sym p le lk kt
  have xy := live_normal r zero ee probe change law eq quiet de df both le xe ye
    (fun u lu => echo_quiet sym p ia ki (local_incidence xi) ((dir u).mp lu))
    (fun u lu => echo_quiet sym p jb kj (local_incidence yj) ((dir u).mp lu))
  have xj := (echo_line sym p xe (show Contact.A Q x y from .inl (am_rev xy)) ye j).mpr yj
  exact (echo_line sym p xe xi ia j).mp xj

/-- For off-direction inputs a shared reading cannot be blank,
    so the common reading supplies a common contact. -/
theorem live_contacts (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (a b : X) (off : ¬ Contact.A Q a b) : ∃ t, Q a t ∧ Q b t := by
  obtain ⟨k,t,kt,same⟩ := eq a b
  rcases probe k a with ⟨l,kl,al⟩|miss
  · exact ⟨l,al,(same l kl).mp al⟩
  exact (off (live_direction r zero ee probe change law eq quiet de df both kt miss
    (fun i ki bi => miss i ki ((same i ki).mpr bi)))).elim

#print axioms live_common
#print axioms live_direction
#print axioms live_contacts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
