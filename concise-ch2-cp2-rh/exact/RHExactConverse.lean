import RHExactInputs
import RHSilenceNeeded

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


/-- Translate the first input to the blank. All equalizing
    directions are then silent on the same translated difference.
    This uses only the existing marked construction. -/
theorem exact_equalize (w : rw_marked Q e o f M D P) :
    ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l := by
  intro x y
  obtain ⟨k,nk,same⟩ := rsl_join w x y
  obtain ⟨t,kt⟩ := (ag_classify w k).resolve_left nk
  refine ⟨k,t,kt,(frame_directional w.1).mpr same,?_⟩
  intro l read
  obtain ⟨_,m,ox⟩ := rsl_move w x
  obtain ⟨z,zy⟩ := m.onto y
  have zero := ra_origin w
  rcases ag_classify w z with blank|⟨s,zs⟩
  · exact .inl (pmx_row w.1 (pmx_of m) ox zy (fun i =>
      ⟨fun oi => (zero i oi).elim,fun zi => (blank i zi).elim⟩))
  right
  rcases ag_classify w l with blank|⟨u,lu⟩
  · exact .inr (fun ⟨i,_,li⟩ => blank i li)
  have nz : ¬ Origin Q z := fun h => h s zs
  have nl : ¬ Origin Q l := fun h => h u lu
  have kz : sx_quiet Q k z := fun i ki zi =>
    zero i (((m.compare nk ox zy).mpr same i ki).mpr zi)
  have lz : sx_quiet Q l z := fun i li zi =>
    zero i (((m.compare nl ox zy).mpr ((frame_directional w.1).mp read) i li).mpr zi)
  exact frame_direction.mpr (af_shorten w nk nz (af_back w nz kz) (af_back w nz lz))

/-- The comparison does not depend on the scale of the second
    representative. It only has to be live. -/
theorem exact_transfer (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (fg : Contact.A Q f g) (le : Q l e) (lg : Q l g)
    (h : CrossReading Q e f d a b c) : CrossReading Q e g l a b c := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have gf := sym _ _ lg
  have fs := sym _ _ df
  have dir := echo_line sym p fs fg gf
  have quiet (i : X) (gi : Contact.A Q g i) := (perp e).1.mp (.inl am_refl) i ((dir i).mpr gi)
  obtain ⟨v,out⟩ := silence_total sym p zero ee quiet probe join le lg a b h.1 h.2.1
  have old := silence_replace sym p gf (local_incidence fg) fs out
  have vc := diag_unique r both de df (silence_transfer r ee perp probe de df unit le old) h
  exact corner_name out am_refl am_refl vc

#print axioms exact_equalize
#print axioms exact_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
