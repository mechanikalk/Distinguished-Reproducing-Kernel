import RHProbeInputs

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


/-- The earlier global agreement condition implies the local test
    even at references which were not selected by the search. -/
theorem probe_local (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (ks : Q k s) : ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j := by
  intro f i j r quiet miss h _ a _
  rcases echo_cases sym p ks f with blank|⟨t,ft⟩
  · exact h.1 a (.inr (fun ⟨b,fb,_⟩ => blank b fb))
  have off := echo_off sym p ft quiet (.inl am_refl) (.inl am_refl) ft ks
  have fj := exact_axis sym ft h
  exact exact_two sym p equalize ft off h.1
    (fun b kb => ⟨fun ib => (miss b kb ib).elim,
      fun jb => (echo_quiet sym p ft quiet fj kb jb).elim⟩) a

/-- Extend the earlier composition rule to an equivalence. The
    initial reading supplies a representative for b, even at k=e. -/
theorem probe_uniform (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  have rule := exact_uniform h
  obtain ⟨r,ee,project,join,_,f,perp,laws⟩ := h
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨⟨_,zero⟩,probe⟩ := corner_search sym p ee ((perp e).1.mp (.inl am_refl)) project
  obtain ⟨d,de,df⟩ := silence_joint sym p ee (fun x => (perp x).2) join
  obtain ⟨unit,assoc⟩ := laws d de df
  have both := silence_rows r zero ee probe perp de df unit assoc
  intro g l quiet le lg k a b z u v ke az eu
  refine ⟨rule g l quiet le lg k a b z u v ke az eu,?_⟩
  intro ev
  have fg := (perp g).2.mpr quiet
  have go {i x y w : X} (h : CrossReading Q e g i x y w) :=
    silence_replace sym p (sym _ _ lg) (local_incidence fg) (sym _ _ df) h
  have eg (s : X) (gs : Contact.A Q g s) (es : Q e s) :=
    echo_quiet sym p (sym _ _ lg) quiet gs (.inl am_refl) (sym _ _ es)
  obtain ⟨t,_,gt,tb,_⟩ := az.2.2.2
  have cross : ∃ x, Contact.Agree Q e u x ∧ Contact.Agree Q g t x :=
    echo_cross sym p zero ee (sym _ _ lg) eg (fun j i next => next (probe j i))
      (fun i j off next => next (join i j off)) u t (fun x => x)
  obtain ⟨x,ux,tx⟩ := cross
  obtain ⟨w,ew,xw⟩ := echo_project sym p zero ke (probe k x)
  have uw : CrossReading Q e g k u b w :=
    ⟨eu.2.2.1,az.2.1,ew,t,x,gt,tb,fun i ei => (ux i ei).symm,fun i gi => (tx i gi).symm,xw⟩
  have zw := rule g l quiet le lg k a b z u w ke az eu uw
  have wv := diag_unique r both de df
    (silence_transfer r ee perp probe de df unit le (go zw))
    (silence_transfer r ee perp probe de df unit le (go ev))
  exact corner_name uw am_refl am_refl wv

/-- All local tests are necessary at the same mark. -/
theorem probe_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    Q e e ∧ (∃ x y, ¬ Q x y) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨r,ee,_,tests⟩ := silence_needed s
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨_,miss,cells,equalize,_⟩ := exact_needed s
  refine ⟨ee,miss,cells,?_,probe_uniform (silence_mutual ⟨r,ee,tests⟩)⟩
  intro x y
  obtain ⟨k,t,kt,xy,_⟩ := equalize x y
  exact ⟨k,t,kt,xy,probe_local sym p equalize kt⟩

#print axioms probe_local
#print axioms probe_uniform
#print axioms probe_needed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
