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

/-- A paired change acts on the three values at once, keeping the
    direction of the reading fixed. -/
theorem corner_pair (sym : ∀ x y, Q x y → Q y x)
    (pair : sc_pair Q H G) (ai : H a i) (bj : H b j) (cu : H c u)
    (h : CrossReading Q e f k a b c) : CrossReading Q e f k i j u := by
  obtain ⟨ea,eb,ec,t,x,ft,tb,xa,xt,xc⟩ := h
  obtain ⟨s,ts⟩ := pair.1.1 t
  obtain ⟨y,xy⟩ := pair.1.1 x
  have move {v w l} (vw : H v w) (lv : Contact.A Q l v) : Contact.A Q l w :=
    frame_direction.mpr ((pair.1.2.2 vw l).mp (frame_direction.mp lv))
  exact ⟨move ai ea,move bj eb,move cu ec,s,y,move ts ft,
    (diag_pair sym pair ts bj).mpr tb,(diag_pair sym pair xy ai).mpr xa,
    (diag_pair sym pair xy ts).mpr xt,(diag_pair sym pair xy cu).mpr xc⟩

theorem corner_name (h : CrossReading Q e f k a b c)
    (ai : Contact.Row Q a i) (bj : Contact.Row Q b j) (cu : Contact.Row Q c u) :
    CrossReading Q e f k i j u := by
  obtain ⟨ea,eb,ec,t,x,ft,tb,xa,xt,xc⟩ := h
  exact ⟨frame_direction.mpr (am_along (frame_direction.mp ea) ai),
    frame_direction.mpr (am_along (frame_direction.mp eb) bj),
    frame_direction.mpr (am_along (frame_direction.mp ec) cu),t,x,ft,
    fun l kl => (tb l kl).trans (bj l),fun l el => (xa l el).trans (ai l),xt,
    fun l kl => (xc l kl).trans (cu l)⟩

/-- Association at the unit extends to each live first argument. -/
theorem corner_assoc (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (xs : Q x s) (ab : CrossReading Q e f d a b c) (xa : CrossReading Q e f d x a u)
    (xc : CrossReading Q e f d x c v) : CrossReading Q e f d u b v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨_,_,pair,ex⟩ := echo_move sym norm ee xa.1 xs
  obtain ⟨i,ia⟩ := pair.1.2.1 a
  obtain ⟨j,jb⟩ := pair.1.2.1 b
  obtain ⟨l,lc⟩ := pair.1.2.1 c
  obtain ⟨m,mu⟩ := pair.1.2.1 u
  obtain ⟨n,nv⟩ := pair.1.2.1 v
  have back := rb_shift_back pair
  exact corner_pair sym pair mu jb nv (assoc i j l m n
    (corner_pair sym back ia jb lc ab) (corner_pair sym back ex ia mu xa)
    (corner_pair sym back ex lc nv xc))

/-- A live first-axis value can be read by a positive test in
    every direction meeting the unit. -/
theorem corner_hit (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q) (ke : Q k e)
    (ea : Contact.A Q e a) (as' : Q a s) : ∃ t, Contact.A Q k t ∧ Q a t := by
  obtain ⟨_,_,pair,h⟩ := echo_move sym norm (sym _ _ ke) ea as'
  obtain ⟨t,kt⟩ := pair.2.1.1 k
  exact ⟨t,frame_direction.mpr ((pair.2.1.2.2 kt k).mp am_unit),
    (pair.2.2 h kt).mp (sym _ _ ke)⟩

#print axioms corner_pair
#print axioms corner_name
#print axioms corner_assoc
#print axioms corner_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
