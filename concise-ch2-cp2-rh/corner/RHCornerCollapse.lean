import RHCornerSplit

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

/-- Idempotence at e leaves just one live row on the first axis.
    Solve x ⊕ e = z and x ⊕ b = e. Then
    x ⊕ b = (x ⊕ x) ⊕ b = x ⊕ (x ⊕ b) = z. -/
theorem corner_thin (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (dd : Q d d) (ez : Contact.A Q e z) (zl : Q z l) : Contact.Row Q z e := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨x,h⟩ := corner_left r zero ee ff fe probe join de df ez zl
  rcases echo_cases sym norm ee x with empty|⟨s,xs⟩
  · exact diag_unique r both de df h (corner_zero r empty ee fe de df)
  obtain ⟨_,_,pair,ex⟩ := echo_move sym norm ee h.1 xs
  have idemp := corner_pair sym pair ex ex ex ((corner_cell r ee ff both de df).mp dd)
  obtain ⟨_,g⟩ := corner_right r zero ee ff fe probe join de df h.1 xs
    (.inl (fun _ => Iff.rfl)) ee
  exact diag_unique r both de df (corner_assoc r ee assoc xs g idemp h) g

/-- A collapse on one axis propagates to every live direction. -/
theorem corner_radial (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (thin : ∀ i j, Contact.A Q e i → Q i j → Contact.Row Q i e)
    (ks : Q k s) (kt : Contact.A Q k t) (tu : Q t u) : Contact.Row Q k t := by
  obtain ⟨_,_,pair,move⟩ := echo_move sym norm ks kt tu
  obtain ⟨i,ei⟩ := pair.1.1 e
  obtain ⟨j,ej⟩ := pair.2.1.1 e
  have ie := thin i j (frame_direction.mpr (pair.1.aligned ei)) ((pair.2.2 ei ej).mp ee)
  exact echo_pin sym norm (repeat_paired.mpr pair) ei move ee ((ie e).mpr ee)

/-- Every contact in this case starts from a self-contacting row.
    The conclusion makes no reference to marks. -/
theorem corner_loops (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (thin : ∀ i j, Contact.A Q e i → Q i j → Contact.Row Q i e)
    (xt : Q x t) : Q x x := by
  obtain ⟨v,xv,dir,_⟩ := normalize_target sym norm xt
  have row := corner_radial sym norm ee thin xt ((dir x).mp (.inl (fun _ => Iff.rfl)))
    (sym _ _ xv)
  exact (row x).mpr (sym _ _ xv)

/-- The four possible pairs of readings exhaust the entire table,
    including the possibility of repeated names. -/
theorem corner_rows (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (thin : ∀ i j, Contact.A Q e i → Q i j → Contact.Row Q i e)
    (x : X) : Contact.Row Q x o ∨ Contact.Row Q x e ∨ Contact.Row Q x f ∨ Contact.Row Q x d := by
  have read {k} (kk : Q k k) (y : X) (yk : Q y k) (xt : ∃ t, Contact.A Q k t ∧ Q x t) :
      Contact.Agree Q k x y := by
    obtain ⟨t,kt,h⟩ := xt
    have row := corner_radial sym norm ee thin kk kt (sym _ _ h)
    exact (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ ((row x).mpr (sym _ _ h))) yk)
  rcases probe e x with first|miss
  · rcases probe f x with second|silent
    · exact .inr (.inr (.inr (both _ _ (read ee d de first) (read ff d df second))))
    exact .inr (.inl (both _ _ (read ee e ee first)
      (fun t ft => ⟨fun h => (silent t ft h).elim,fun h => (fe t ft h).elim⟩)))
  rcases probe f x with second|silent
  · exact .inr (.inr (.inl (both _ _ (fun t et => ⟨fun h => (miss t et h).elim,
      fun h => (echo_quiet sym norm ee fe et (.inl (fun _ => Iff.rfl)) (sym _ _ h)).elim⟩)
      (read ff f ff second))))
  exact .inl (both _ _ (fun t et => ⟨fun h => (miss t et h).elim,fun h => (zero t h).elim⟩)
    (fun t ft => ⟨fun h => (silent t ft h).elim,fun h => (zero t h).elim⟩))

#print axioms corner_thin
#print axioms corner_radial
#print axioms corner_loops
#print axioms corner_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
