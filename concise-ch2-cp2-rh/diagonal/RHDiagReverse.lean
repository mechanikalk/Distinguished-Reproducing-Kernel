import RHDiagAgreement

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

/-- A single incidence at the common test supplies the missing
    predecessor. This uses no perpendicular motion. -/
theorem diag_predecessor (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (de : Q d e) (df : Q d f)
    (ce : Q c e) (dc : ∀ t, Contact.A Q d t → ¬ Q c t) :
    ∃ n, Contact.A Q e n ∧ LocalStep Q e f n o := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨b,fb,cb⟩ := echo_self sym p zero ff (probe f c)
  obtain ⟨n,en,bn⟩ := echo_project sym p zero de (probe d b)
  have eo : Contact.A Q e o := .inr (fun ⟨i,_,oi⟩ => zero i oi)
  exact ⟨n,en,d,de,df,fun t ft => ⟨fun h => (echo_quiet sym p ee fe en ft h).elim,
    fun h => (zero t h).elim⟩,n,b,c,o,en,fun _ _ => Iff.rfl,fb,
    fun t dt => (bn t dt).symm,ce,fun t ft => (cb t ft).symm,eo,
    fun t dt => ⟨fun h => (zero t h).elim,fun h => (dc t dt h).elim⟩,fun _ _ => Iff.rfl⟩

/-- Reflection of every comparison follows from the restricted
    forward tests and one silent entry on the common direction. -/
theorem diag_reflect (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (test : ∀ k x a u v, Q k e → (k = d ∨ Contact.A Q f x) → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (ce : Q c e) (dc : ∀ t, Contact.A Q d t → ¬ Q c t) :
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have total := echo_step r zero ee ff fe probe join
  have run := echo_run sym p ee fe
  have h := (spin_quiet sym).mpr fe
  have send := diag_agreement r zero ee ff fe probe join both de df test
  have m := cancel_forward sym total (fun k x a u v ke fa =>
    send k x a u v ke ((cancel_axis sym ee run total both h).mp fa))
  obtain ⟨n,en,no⟩ := diag_predecessor r zero ee ff fe probe de df ce dc
  obtain ⟨N,g,_,left⟩ := cancel_left sym ee run zero m h both en no
  have rows := cancel_alias total g.1 left
  have vis (x : X) : sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f := by
    rcases probe f x with ⟨t,ft,xt⟩|miss
    · obtain ⟨_,_,q,move⟩ := echo_move sym p ff ft (sym _ _ xt)
      obtain ⟨i,ix⟩ := q.2.1.2.1 x
      exact .inr ⟨_,_,i,rb_shift_back (sc_swap sym q),ix,((sc_swap sym q).2.2 ix move).mpr xt⟩
    exact .inl ((spin_quiet sym).mpr miss)
  have proxy := step_proxy sym ee run zero rows h vis ff m
  have direct : ∀ {k x y u v}, Q k e → LocalStep Q e f x u → LocalStep Q e f y v →
      (Same Q k x y ↔ Same Q k u v) := step_reflect sym ee run rows h m proxy
  refine lift_equality.mpr ⟨total,?_⟩
  intro k x y u v xu yv
  have eq := step_all (k:=k) sym ee run rows ff h vis m direct xu yv
  exact (frame_directional sym).trans (eq.trans (frame_directional sym).symm)

#print axioms diag_predecessor
#print axioms diag_reflect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
