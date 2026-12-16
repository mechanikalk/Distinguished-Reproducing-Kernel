import RowAreaObserve

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}

/-- A binary test that obeys the same exchange of inputs as the contact
    relation, for every family allowed by the four contact tests.
    The definition uses no mark or distinguished response. -/
def hs_transport (Q R : X → X → Prop) :=
  ∀ Z, (∀ o, Origin Q o → rpb_test Q o Z) →
    ∀ x y v k u t, Z x y v u → Z y x k t → (R u k ↔ R v t)

theorem hs_transport_contact (blank : Origin Q o) : hs_transport Q Q := by
  intro Z tests x y v k u t l r
  exact (tests o blank).2.2.2 l r

/-- Each level of the recovered pairing obeys every such exchange. -/
theorem hs_transport_value (w : rw_marked Q e o f M D P) (a : X) :
    hs_transport Q (fun x y => ap_value Q e o x y a) := by
  intro Z tests x y v k u t l r
  have p := tests o (ra_origin w)
  have same {b c} (uk : ap_value Q e o u k b) (vt : ap_value Q e o v t c) : SameRow Q b c :=
    rpb_adj w p (rpb_include w p l) (rpb_include w p r) uk vt
  constructor
  · intro h
    obtain ⟨b,g,_⟩ := ap_total w v t
    exact ap_compat w g am_refl am_refl (am_rev (same h g))
  intro h
  obtain ⟨b,g,_⟩ := ap_total w u k
  exact ap_compat w g am_refl am_refl (same g h)

theorem hs_transport_step (w : rw_marked Q e o f M D P) (h : hs_transport Q R)
    (l : rmv Q e o x y v u) (r : rmv Q e o y x k t) : R u k ↔ R v t :=
  h (rmv Q e o) (fun b ob => ((rax_admission w).mpr (raq_canonical w) b ob).1)
    x y v k u t l r

/-- The response labelled by minus the transverse direction and that
    direction is projection onto the unit axis. Its adjoint fixes e.
    Any name of the projected row is an allowed image. -/
theorem hs_transport_axis (w : rw_marked Q e o f M D P)
    (h : ∀ {i j v k u t}, rmv Q e o i j v u → rmv Q e o j i k t → (R u k ↔ R v t))
    (xe : ap_value Q e o x e a) : R x e ↔ R a e := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  obtain ⟨b,c,p,rb,rc,cf,bp⟩ := av_coordinates w x
  obtain ⟨xb,xc⟩ := ap_coordinates w bp cf rb
  obtain ⟨n,en,_⟩ := g.inverse e
  obtain ⟨d,fd,_⟩ := g.inverse f
  obtain ⟨q,cd,_⟩ := am_total w rc d
  have pq := ag_distrib w fd cf cd (am_zero_right w rc)
  obtain ⟨z,xq⟩ := g.reversible.toProbeSum.total x q
  have za := am_trans (g.assoc bp pq xq (zero b).2) (ap_unique w xb xe)
  have left : rmv Q e o d f x a :=
    ⟨c,q,xc,cd,(ag_rows w am_refl am_refl za).mp xq⟩
  have ef := (ap_coordinates w (zero e).2 am_zero_left am_unit).2
  have ed := ah_right w ef (an_self w en) ((an_left w en).mpr fd) am_zero_left
  have right : rmv Q e o f d e e := ⟨o,o,ed,am_zero_left,(zero e).2⟩
  exact (h left right).symm

/-- Move y onto the unit column with the adjoint of a single response.
    Project its other argument. Neither step divides by a reading. -/
theorem hs_move_reduce (w : rw_marked Q e o f M D P)
    (h : ∀ {i j v k u t}, rmv Q e o i j v u → rmv Q e o j i k t → (R u k ↔ R v t))
    (xy : ap_value Q e o x y a) : R x y ↔ R a e := by
  obtain ⟨b,eb⟩ := (an_group w).reversible.onto e y
  obtain ⟨u,l⟩ := rmv_total w e b x
  have r : rmv Q e o b e e y := ⟨e,b,ap_scalar w am_unit,am_one_left,eb⟩
  obtain ⟨c,ue,_⟩ := ap_total w u e
  have read := ap_compat w ue am_refl am_refl (rmv_adj w l r ue xy)
  exact (h l r).symm.trans (hs_transport_axis w h read)

theorem hs_transport_reduce (w : rw_marked Q e o f M D P) (h : hs_transport Q R)
    (xy : ap_value Q e o x y a) : R x y ↔ R a e :=
  hs_move_reduce w (fun l r => hs_transport_step w h l r) xy

/-- Tests compatible with all responses are exactly the predicates
    of the pairing. Constancy includes every name of its value. -/
theorem hs_transport_iff (w : rw_marked Q e o f M D P) :
    hs_transport Q R ↔ ∀ x y a, ap_value Q e o x y a → (R x y ↔ R a e) := by
  refine ⟨fun h _ _ _ => hs_transport_reduce w h,?_⟩
  intro col Z tests x y v k u t l r
  obtain ⟨a,uk,_⟩ := ap_total w u k
  have vt := (hs_transport_value w a Z tests x y v k u t l r).mp uk
  exact (col u k a uk).trans (col v t a vt).symm

/-- Equality of pairings, with neither a chosen unit nor scalar names
    in the test. Each direction uses every permitted binary predicate. -/
theorem hs_position_iff (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y a) (uv : ap_value Q e o u v b) :
    (∀ R, hs_transport Q R → (R x y ↔ R u v)) ↔ SameRow Q a b := by
  constructor
  · intro h
    exact ap_unique w ((h _ (hs_transport_value w a)).mp xy) uv
  intro ab R h
  exact (hs_transport_reduce w h (ap_compat w xy am_refl am_refl ab)).trans
    (hs_transport_reduce w h uv).symm

/-- Obtain the scalar label by testing the unit column. This formula
    names only contacts, a unit, directions and admissible exchanges. -/
def hs_label (Q : X → X → Prop) (e x y a : X) :=
  Aligned Q e a ∧ ∀ R, hs_transport Q R → (R x y ↔ R a e)

theorem hs_label_iff (w : rw_marked Q e o f M D P) :
    ap_value Q e o x y a ↔ hs_label Q e x y a := by
  refine ⟨fun h => ⟨h.1,fun _ p => hs_transport_reduce w p h⟩,?_⟩
  intro h
  exact (h.2 _ (hs_transport_value w a)).mpr (ap_scalar w h.1)

#print axioms hs_transport
#print axioms hs_transport_contact
#print axioms hs_transport_value
#print axioms hs_transport_step
#print axioms hs_transport_axis
#print axioms hs_move_reduce
#print axioms hs_transport_reduce
#print axioms hs_transport_iff
#print axioms hs_position_iff
#print axioms hs_label
#print axioms hs_label_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
