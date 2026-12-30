import RHLiveSilent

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


/-- At any k meeting e, the equation with first input e and
    blank output has at most one second input row. A single
    comparison moving e to its opposite works for every k. -/
theorem live_cancel (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f)
    (ke : Q k e) (a b : X) (ha : CrossReading Q e f k e a o)
    (hb : CrossReading Q e f k e b o) : Contact.Row Q a b := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨n,s,ns,neg⟩ := live_opposite r zero ee probe change law eq quiet de df
  obtain ⟨H,_,pair,en⟩ := echo_move sym p ee neg.2.1 ns
  obtain ⟨u,au⟩ := pair.1.1 a
  obtain ⟨v,bv⟩ := pair.1.1 b
  obtain ⟨w,ow⟩ := pair.1.1 o
  have zw := (sc_origin pair ow).mp zero
  have wo : Contact.Row Q w o := fun i => ⟨fun h => (zw i h).elim,fun h => (zero i h).elim⟩
  have fe (i : X) (fi : Contact.A Q f i) (ei : Q e i) :=
    echo_quiet sym p (sym _ _ df) quiet fi (.inl am_refl) (sym _ _ ei)
  have pin {x y} (xy : H x y) (h : CrossReading Q e f k e x o) : Contact.Row Q y e := by
    have ny := corner_name (corner_pair sym pair en xy ow h) am_refl am_refl wo
    have oy := (law f d quiet de df k n y o o e ke ny neg).mpr (corner_one zero fe)
    exact live_zero r zero ee probe change law eq quiet de df ke oy
  have ue := pin au ha
  have ve := pin bv hb
  have back := rb_shift_back pair
  exact rw_pair_congr back au bv (fun i => (ue i).trans (ve i).symm)

/-- A live direction k meeting e has at most one silent row
    normalized at e. The comparison at f can be read through k
    unless k was e itself. -/
theorem live_normal (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (ke : Q k e) (xe : Q x e) (ye : Q y e)
    (kx : ∀ i, Contact.A Q k i → ¬ Q x i)
    (ky : ∀ i, Contact.A Q k i → ¬ Q y i) : Contact.Row Q x y := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have silent {a} (ka : ∀ i, Contact.A Q k i → ¬ Q a i) : Contact.Agree Q k a o :=
    fun i ki => ⟨fun ai => (ka i ki ai).elim,fun oi => (zero i oi).elim⟩
  rcases probe f k with ⟨t,ft,kt⟩|empty
  · obtain ⟨u,fu,xu⟩ := echo_self sym p zero (sym _ _ df) (probe f x)
    obtain ⟨v,fv,yv⟩ := echo_self sym p zero (sym _ _ df) (probe f y)
    obtain ⟨a,ea,ua⟩ := echo_project sym p zero ke (probe k u)
    obtain ⟨b,eb,vb⟩ := echo_project sym p zero ke (probe k v)
    have eo : Contact.A Q e o := .inr (fun h => Exists.elim h (fun i g => zero i g.2))
    have ab := live_cancel r zero ee probe change law eq quiet de df ke a b
      ⟨.inl am_refl,ea,eo,u,x,fu,ua,echo_read sym p ee (.inl am_refl) xe ee,xu,silent kx⟩
      ⟨.inl am_refl,eb,eo,v,y,fv,vb,echo_read sym p ee (.inl am_refl) ye ee,yv,silent ky⟩
    have uv := echo_separate sym p (sym _ _ kt)
      ((echo_line sym p (sym _ _ df) ft (sym _ _ kt) u).mp fu)
      ((echo_line sym p (sym _ _ df) ft (sym _ _ kt) v).mp fv)
      (fun i ki => (ua i ki).trans ((ab i).trans (vb i ki).symm))
    exact both x y (echo_read sym p ee (.inl am_refl) xe ye)
      (fun i fi => (xu i fi).trans ((uv i).trans (yv i fi).symm))
  have ek := both e k (echo_read sym p ee (.inl am_refl) ee ke)
    (fun i fi => ⟨fun ei => (echo_quiet sym p (sym _ _ df) quiet fi
      (.inl am_refl) (sym _ _ ei)).elim, fun ki => (empty i fi ki).elim⟩)
  exact (kx e (.inl ek) xe).elim

#print axioms live_cancel
#print axioms live_normal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
