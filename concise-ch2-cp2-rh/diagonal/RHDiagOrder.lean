import RHDiagCorner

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

/-- The two orders of arbitrary paired changes are detected at one
    positive entry. Only the diagonal direction needs turn tests.
    At the normalized points ordinary silence suffices. -/
theorem diag_order (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (de : Q d e) (df : Q d f)
    (pencil : ∀ p, Q p f → ∃ q, Q q e ∧ ∀ t, Contact.A Q p t → ¬ Q q t)
    (turn : ∀ x, Contact.A Q d x → ∃ v, PathTurn Q f e x v) : hs_pair_order Q := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have axis := normalize_axis sym p ee
  obtain ⟨c,dc⟩ := turn d (.inl (fun _ => Iff.rfl))
  intro H G A B y a b l m pair other ya ab yl lm
  obtain ⟨i,id'⟩ := other.2.1.2.1 d
  have off : ¬ Contact.A Q i f := by
    intro h
    have fd := frame_direction.mpr ((other.2.1.2.2 id' f).mp
      (frame_direction.mp (local_incidence h)))
    exact fe d fd (sym _ _ de)
  obtain ⟨s,is',fs⟩ := join i f off
  obtain ⟨q,qe,sq⟩ := pencil s (sym _ _ fs)
  obtain ⟨t,st⟩ := other.1.1 s
  have td := (other.2.2 st id').mp (sym _ _ is')
  obtain ⟨x,dx⟩ := pair.2.1.1 d
  obtain ⟨v,xv⟩ := turn x (frame_direction.mpr (pair.2.1.aligned dx))
  obtain ⟨w,vw⟩ := pair.1.1 v
  have cw := diag_pull r zero ee ff fe probe eq de df dc (sc_swap sym pair) dx xv vw
  obtain ⟨u,su⟩ := pair.1.1 s
  obtain ⟨k,uk⟩ := other.1.1 u
  obtain ⟨j,tj⟩ := pair.1.1 t
  obtain ⟨n,cn⟩ := other.1.1 c
  obtain ⟨z,wz⟩ := other.1.1 w
  have nq := ((incidence_match sym ee axis).mpr (dc.2 s q (sym _ _ fs) qe sq)
    _ _ (repeat_paired.mpr other) n t cn st).mpr td
  have zq := (rw_pair_congr other cn wz cw q).mp nq
  have kx := ((incidence_match sym ee axis).mpr (xv.2 s q (sym _ _ fs) qe sq)
    _ _ (repeat_paired.mpr (sc_join pair other)) z k ⟨w,vw,wz⟩ ⟨u,su,uk⟩).mp zq
  exact diag_pin sym p (sc_join pair other) (sc_join other pair)
    ⟨u,su,uk⟩ ⟨t,st,tj⟩ kx ((pair.2.2 tj dx).mp td) ⟨a,ya,ab⟩ ⟨l,yl,lm⟩

#print axioms diag_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
