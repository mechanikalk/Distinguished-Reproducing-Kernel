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

/-- Read an intersection at k. The first reading is a. The
    second is represented on f by t, which reads b at k.
    All three reported values lie on the first direction. -/
def CrossReading (Q : X → X → Prop) (e f k a b c : X) :=
  Contact.A Q e a ∧ Contact.A Q e b ∧ Contact.A Q e c ∧
  ∃ t x, Contact.A Q f t ∧ Contact.Agree Q k t b ∧ Contact.Agree Q e x a ∧
    Contact.Agree Q f x t ∧ Contact.Agree Q k x c

/-- At d the geometry computes a value at every pair of arguments.
    No algebraic operations or motion tests are needed. -/
theorem diag_total (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) : ∃ c, CrossReading Q e f d a b c := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨t,ft,bt⟩ := echo_project sym norm zero df (probe d b)
  have cross : ∃ x, Contact.Agree Q e a x ∧ Contact.Agree Q f t x :=
    echo_cross sym norm zero ee ff fe (fun k i go => go (probe k i))
      (fun i j off go => go (join i j off)) a t (fun h => h)
  obtain ⟨x,ax,tx⟩ := cross
  obtain ⟨c,ec,xc⟩ := echo_project sym norm zero de (probe d x)
  exact ⟨c,ea,eb,ec,t,x,ft,fun i di => (bt i di).symm,fun i ei => (ax i ei).symm,
    fun i fi => (tx i fi).symm,xc⟩

/-- An intersection with the prescribed readings has the
    same diagonal reading as the original intersection. -/
theorem diag_value (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (df : Q d f)
    (h : CrossReading Q e f d a b c) (xa : Contact.Agree Q e x a)
    (xt : Contact.Agree Q f x t) (ft : Contact.A Q f t) (tb : Contact.Agree Q d t b) :
    Contact.Agree Q d x c := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨_,_,_,s,y,fs,sb,ya,ys,yc⟩ := h
  have ts := echo_separate sym norm (sym _ _ df) ft fs (fun i di => (tb i di).trans (sb i di).symm)
  have xy := both x y (fun i ei => (xa i ei).trans (ya i ei).symm)
    (fun i fi => (xt i fi).trans ((ts i).trans (ys i fi).symm))
  exact fun i di => (xy i).trans (yc i di)

theorem diag_unique (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (h : CrossReading Q e f d a b c) (g : CrossReading Q e f d a b z) : Contact.Row Q c z := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨_,_,ez,t,x,ft,tb,xa,xt,xz⟩ := g
  have xc := diag_value r both df h xa xt ft tb
  exact echo_separate sym norm (sym _ _ de) h.2.2.1 ez (fun i di => (xc i di).symm.trans (xz i di))

/-- The special first input e gives precisely the original step
    on the first direction, even when representatives repeat. -/
theorem diag_one (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) :
    CrossReading Q e f d e a b ↔ LocalStep Q e f a b := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  constructor
  · rintro ⟨_,_,_,t,x,ft,ta,xe,xt,xb⟩
    exact ⟨d,de,df,fun i fi => ⟨fun h => (echo_quiet sym norm ee fe ea fi h).elim,
      fun h => (echo_quiet sym norm ee fe eb fi h).elim⟩,a,t,x,b,ea,fun _ _ => Iff.rfl,ft,
      fun i di => (ta i di).symm,(xe e (.inl (fun _ => Iff.rfl))).mpr ee,
      fun i fi => (xt i fi).symm,eb,fun i di => (xb i di).symm,fun _ _ => Iff.rfl⟩
  rintro ⟨k,ke,kf,anchor⟩
  obtain ⟨_,i,t,x,j,ei,ai,ft,it,xe,tx,ej,jx,bj⟩ :=
    local_rename (local_corner sym both ke kf de df) anchor
  have ia := echo_separate sym norm ee ea ei ai
  have jb := echo_separate sym norm ee eb ej bj
  exact ⟨.inl (fun _ => Iff.rfl),ea,eb,t,x,ft,fun u du => ((ia u).trans (it u du)).symm,
    (frame_directional sym).mpr (rb_shift_meet sym xe ee),fun u fu => (tx u fu).symm,
    fun u du => ((jb u).trans (jx u du)).symm⟩

#print axioms CrossReading
#print axioms diag_total
#print axioms diag_value
#print axioms diag_unique
#print axioms diag_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
