import RHSilenceLive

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

/-- Transfer all first arguments to d. Scale a live one from e.
    A blank one leaves the second value unchanged. -/
theorem silence_transfer (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (ke : Q k e) (h : CrossReading Q e f k a b c) :
    CrossReading Q e f d a b c := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  rcases echo_cases sym norm ee a with blank|⟨s,hit⟩
  · obtain ⟨_,eb,ec,t,x,ft,tb,xa,xt,xc⟩ := h
    have fx := (perp x).2.mpr (fun i ei g => blank i ((xa i ei).mp g))
    obtain ⟨v,fv,dir,_⟩ := normalize_target sym norm (sym _ _ df)
    have same := echo_separate sym norm fv fx ft
      (fun i vi => xt i (local_incidence ((dir i).mpr (local_incidence vi))))
    have bc := echo_separate sym norm (sym _ _ ke) eb ec
      (fun i ki => (tb i ki).symm.trans ((same i).symm.trans (xc i ki)))
    exact corner_name (silence_blank sym norm blank ((perp e).1.mp (.inl am_refl))
      probe de df eb) am_refl am_refl bc
  obtain ⟨_,_,pair,ea⟩ := echo_move sym norm ee h.1 hit
  obtain ⟨i,ib⟩ := pair.1.2.1 b
  obtain ⟨j,jc⟩ := pair.1.2.1 c
  exact corner_pair sym pair ea ib jc (unit k i j ke
    (corner_pair sym (rb_shift_back pair) ea ib jc h))

/-- Replacing the second mark by a live point on its direction
    preserves the entire reading relation. -/
theorem silence_replace (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (fs : Q f s)
    (fu : Contact.A Q f u) (ui : Q u i) (h : CrossReading Q e f k a b c) :
    CrossReading Q e u k a b c := by
  have dir := echo_line sym norm fs fu ui
  obtain ⟨ea,eb,ec,t,x,ft,tb,xa,xt,xc⟩ := h
  exact ⟨ea,eb,ec,t,x,(dir t).mp ft,tb,xa,fun j uj => xt j ((dir j).mpr uj),xc⟩

/-- At the new joint point we have a total reading. Transfer to d
    and uniqueness there make the change of joint point reversible. -/
theorem silence_reverse (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (fu : Contact.A Q f u) (uu : Q u u) (ke : Q k e) (ku : Q k u)
    (h : CrossReading Q e f d a b c) : CrossReading Q e u k a b c := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have dir := echo_line sym norm (sym _ _ df) fu uu
  have quiet (i : X) (ui : Contact.A Q u i) := (perp e).1.mp (.inl am_refl) i ((dir i).mpr ui)
  obtain ⟨v,g⟩ := silence_total sym norm zero ee quiet probe join ke ku a b h.1 h.2.1
  have g' := silence_replace sym norm uu (local_incidence fu) (sym _ _ df) g
  have vc := diag_unique r both de df (silence_transfer r ee perp probe de df unit ke g') h
  exact corner_name g am_refl am_refl vc

#print axioms silence_transfer
#print axioms silence_replace
#print axioms silence_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
