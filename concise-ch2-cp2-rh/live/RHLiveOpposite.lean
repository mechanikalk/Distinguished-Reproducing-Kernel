import RHLivePin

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


/-- Match the joint point with the blank. Its equalizing reference
    must have a positive first reading, so we can normalize it. -/
theorem live_opposite (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f) :
    ∃ n s, Q n s ∧ CrossReading Q e f d e n o := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨k,t,kt,same⟩ := eq d o
  have silent (b : X) (kb : Contact.A Q k b) (db : Q d b) := zero b ((same b kb).mp db)
  rcases probe e k with ⟨i,ei,ki⟩|none
  · obtain ⟨_,_,pair,move⟩ := echo_move sym p ee ei (sym _ _ ki)
    obtain ⟨x,xk⟩ := pair.2.1.2.1 k
    have xe := sym _ _ ((pair.2.2 move xk).mpr (sym _ _ ki))
    have kx := frame_direction.mpr ((pair.2.1.2.2 xk k).mpr am_unit)
    have xo : Contact.Agree Q d x o := by
      intro b db
      exact ⟨fun xb => (echo_quiet sym p de silent db kx (sym _ _ xb)).elim,
        fun ob => (zero b ob).elim⟩
    obtain ⟨u,fu,xu⟩ := echo_self sym p zero (sym _ _ df) (probe f x)
    obtain ⟨n,en,un⟩ := echo_project sym p zero de (probe d u)
    have h : CrossReading Q e f d e n o :=
      ⟨.inl am_refl,en,.inr (fun ⟨a,_,oa⟩ => zero a oa),u,x,fu,un,
        echo_read sym p ee (.inl am_refl) xe ee,xu,xo⟩
    rcases echo_cases sym p ee n with blank|⟨s,ns⟩
    · have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
        echo_quiet sym p (sym _ _ df) quiet fb (.inl am_refl) (sym _ _ eb)
      have no : Contact.Row Q n o :=
        fun b => ⟨fun nb => (blank b nb).elim,fun ob => (zero b ob).elim⟩
      have eo := live_unique sym p zero ee fe (law f d quiet de df) o e o
        (corner_one zero fe) (corner_name h am_refl no am_refl)
      exact (zero e ((eo e).mp ee)).elim
    exact ⟨n,s,ns,h⟩
  exact (live_detect r zero ee probe change law de df
    (fun ef => quiet e (.inl am_refl) (sym _ _ ef)) kt none silent).elim

/-- With a live opposite n, the two orders with a=n turn a blank
    first input into an ordinary unit reading. The intermediate
    intersection is needed only to contradict distinct output rows. -/
theorem live_zero (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f)
    (ke : Q k e) (h : CrossReading Q e f k o b z) : Contact.Row Q b z := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have rule := law f d quiet de df
  have fe (t : X) (ft : Contact.A Q f t) (et : Q e t) :=
    echo_quiet sym p (sym _ _ df) quiet ft (.inl am_refl) (sym _ _ et)
  obtain ⟨n,_,_,neg⟩ := live_opposite r zero ee probe change law eq quiet de df
  have backup := h
  obtain ⟨eo,eb,ez,t,_,ft,tb,_⟩ := backup
  have id : CrossReading Q e f k o b b :=
    ⟨eo,eb,eb,t,t,ft,tb,fun i ei =>
      ⟨fun ti => (echo_quiet sym p (sym _ _ df) quiet ft ei ti).elim,fun oi => (zero i oi).elim⟩,
      fun _ _ => Iff.rfl,tb⟩
  apply probe_stable sym p ee eb ez
  intro no
  apply echo_cross sym p zero ee (sym _ _ df) fe (fun i j next => next (probe i j))
    (fun _ _ off next => off (.inr next)) n t
  rintro ⟨x,nx,tx⟩
  obtain ⟨c,ec,xc⟩ := echo_project sym p zero ke (probe k x)
  have nc : CrossReading Q e f k n b c :=
    ⟨neg.2.1,eb,ec,t,x,ft,tb,fun i ei => (nx i ei).symm,fun i fi => (tx i fi).symm,xc⟩
  exact no (live_unique sym p zero ee fe rule c b z
    ((rule k n b c o b ke nc neg).mp id) ((rule k n b c o z ke nc neg).mp h))

#print axioms live_opposite
#print axioms live_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
