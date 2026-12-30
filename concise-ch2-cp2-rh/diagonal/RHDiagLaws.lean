import RHDiagCross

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

/-- Constancy of the reading with first input e and association
    with e as first summand give the two restricted tests. -/
theorem diag_tests (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    ∀ k x a u v, Q k e → (k = d ∨ Contact.A Q f x) → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have one := fun i j (ie : Q i e) (je : Q j e) =>
    both i j ((frame_directional sym).mpr (rb_shift_meet sym ie je))
  have total := echo_step r zero ee ff fe probe join
  intro k x a u v ke which ea xa xu av
  have ev := diag_axis r ee fe both ea av
  have av' := (diag_one r ee fe both de df ea ev).mpr av
  have ux : Contact.Agree Q f u x := fun i fi => xu.elim fun _ h => (h.2.2.1 i fi).symm
  rcases which with rfl|fx
  · obtain ⟨l,el,xl⟩ := echo_self sym norm zero ee (probe e x)
    obtain ⟨t,ft,xt⟩ := echo_self sym norm zero ff (probe f x)
    obtain ⟨b,eb,tb⟩ := echo_project sym norm zero ke (probe _ t)
    obtain ⟨w,lw⟩ := total l
    have ew := diag_axis r ee fe both el lw
    have up := (echo_agree r one xu lw).1 xl
    have sum := assoc l b a w v ⟨el,eb,ea,t,x,ft,tb,xl,xt,xa⟩
      ((diag_one r ee fe both ke df el ew).mpr lw) av'
    exact diag_value r both df sum up (fun i fi => (ux i fi).trans (xt i fi)) ft tb
  have oe := step_unit ee zero sym total ((spin_quiet sym).mpr fe)
  have ue := (echo_agree r one xu oe).1 (fun i ei =>
    ⟨fun h => (echo_quiet sym norm ee fe ei fx (sym _ _ h)).elim,fun h => (zero i h).elim⟩)
  obtain ⟨b,eb,ub⟩ := echo_project sym norm zero ke (probe k u)
  have bval := unit k a b ke ⟨.inl (fun _ => Iff.rfl),ea,eb,x,u,fx,xa,ue,ux,ub⟩
  have bv := diag_unique r both de df bval av'
  exact fun i ki => (ub i ki).trans (bv i)

/-- Conversely, each geometric law is recovered from precisely
    its corresponding restricted test. No selected kernel is used. -/
theorem diag_laws (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (test : ∀ k x a u v, Q k e → (k = d ∨ Contact.A Q f x) → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have one := fun i j (ie : Q i e) (je : Q j e) =>
    both i j ((frame_directional sym).mpr (rb_shift_meet sym ie je))
  constructor
  · rintro k a b ke ⟨_,ea,eb,t,x,ft,ta,xe,xt,xb⟩
    have tx := diag_unit r zero ee fe de df ft ((xe e (.inl (fun _ => Iff.rfl))).mpr ee) xt
    obtain ⟨v,av⟩ := total a
    have xv := test k t a x v ke (.inr ft) ea ta tx av
    have ev := diag_axis r ee fe both ea av
    have vb := echo_separate sym norm (sym _ _ ke) ev eb
      (fun i ki => (xv i ki).symm.trans (xb i ki))
    exact (diag_one r ee fe both de df ea eb).mpr (step_output av vb)
  rintro a b c u v ⟨ea,eb,ec,t,x,ft,tb,xa,xt,xc⟩ au cv
  have first := (diag_one r ee fe both de df ea au.2.2.1).mp au
  have last := (diag_one r ee fe both de df ec cv.2.2.1).mp cv
  obtain ⟨y,xy⟩ := total x
  have yu := (echo_agree r one xy first).1 xa
  have yv := test d x c y v de (.inl rfl) ec xc xy last
  exact ⟨au.2.2.1,eb,cv.2.2.1,t,y,ft,tb,yu,
    fun i fi => xy.elim fun _ h => (h.2.2.1 i fi).symm.trans (xt i fi),yv⟩

#print axioms diag_tests
#print axioms diag_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
