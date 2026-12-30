import RHSilenceOpposite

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

/-- The left identity uses projection in the diagonal direction. -/
theorem silence_blank (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (de : Q d e) (df : Q d f) (ea : Contact.A Q e a) :
    CrossReading Q e f d o a a := by
  obtain ⟨t,ft,at'⟩ := echo_project sym norm zero df (probe d a)
  have eo : Contact.A Q e o := .inr (fun h => Exists.elim h (fun i g => zero i g.2))
  exact ⟨eo,ea,ea,t,t,ft,fun i di => (at' i di).symm,
    fun i ei => ⟨fun h => (echo_quiet sym norm (sym _ _ de) fe ei ft (sym _ _ h)).elim,
      fun h => (zero i h).elim⟩,fun _ _ => Iff.rfl,fun i di => (at' i di).symm⟩

/-- Associate with an arbitrary first input, including the blank. -/
theorem silence_assoc (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (ab : CrossReading Q e f d a b c) (xa : CrossReading Q e f d x a u)
    (xc : CrossReading Q e f d x c v) : CrossReading Q e f d u b v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  rcases echo_cases sym norm ee x with blank|⟨s,xs⟩
  · have au := diag_unique r both de df (silence_blank sym norm blank fe probe de df ab.1) xa
    have cv := diag_unique r both de df (silence_blank sym norm blank fe probe de df ab.2.2.1) xc
    exact corner_name ab au am_refl cv
  exact corner_assoc r ee assoc xs ab xa xc

/-- A single paired change is the additive opposite everywhere
    on the axis. This uses commutation of products at one input. -/
theorem silence_negative (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (comm : hs_pair_order Q)
    (h : CrossReading Q e f d e n o) :
    ∃ H G, sc_pair Q H G ∧ ∀ x y, Contact.A Q e x → H x y → CrossReading Q e f d x y o := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have row {x} (zx : Origin Q x) : Contact.Row Q x o :=
    fun t => ⟨fun g => (zx t g).elim,fun g => (zero t g).elim⟩
  rcases echo_cases sym norm ee n with empty|⟨i,ni⟩
  · have bad := diag_unique r both de df (corner_one zero fe)
      (corner_name h am_refl (row empty) am_refl)
    exact (zero e ((bad e).mp ee)).elim
  obtain ⟨_,_,pair,en⟩ := echo_move sym norm ee h.2.1 ni
  refine ⟨_,_,pair,?_⟩
  intro x y ex xy
  rcases echo_cases sym norm ee x with blank|⟨s,xs⟩
  · have silent (k : X) : Contact.A Q k o := .inr (fun g => Exists.elim g (fun t w => zero t w.2))
    have oo : CrossReading Q e f d o o o :=
      ⟨silent e,silent e,silent e,o,o,silent f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
        fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    exact corner_name oo (am_rev (row blank)) (am_rev (row ((sc_origin pair xy).mp blank))) am_refl
  obtain ⟨_,_,q,ax⟩ := echo_move sym norm ee ex xs
  obtain ⟨b,nb⟩ := q.1.1 n
  obtain ⟨z,oz⟩ := q.1.1 o
  exact corner_name (corner_pair sym q ax nb oz h) am_refl (comm pair q en nb ax xy)
    (row ((sc_origin q oz).mp zero))

#print axioms silence_blank
#print axioms silence_assoc
#print axioms silence_negative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
