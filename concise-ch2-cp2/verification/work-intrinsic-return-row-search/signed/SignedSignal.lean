import SignedFeedbackChannel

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
variable {e o f a b c d g i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

variable {Z : X → X → X → X → Prop}
variable {I J : X → Prop} {a' b' c' d' u' v' x' y' z' : X}

/-- Read a label before and after a single response. Each comparison
    uses the same initial contact. No prescribed propagation equation
    occurs here. -/
def hs_signal (Q : X → X → Prop) (e : X) (Z : X → X → X → X → Prop) (x y a b : X) :=
  (Origin Q y ∧ SameRow Q a b) ∨
    ∃ v u t, Q v y ∧ hs_exchange Q Z y v u e a ∧ Z x y u t ∧ hs_exchange Q Z y v t e b

theorem hs_exchange_axis (w : rw_marked Q e o f M D P) (rule : raq_move Q e o Z)
    (uy : ap_value Q e o u y c) (vy : ap_value Q e o v y g) :
    hs_exchange Q Z y v u e a ↔ am_mul Q e o g a c := by
  have move : ∀ {x l y v t}, am_mul Q e o e x l → Z x y v t → rmv Q e o l y v t :=
    fun ex h => rmv_change w (rule.2 h) (am_congr w am_one_left ex am_refl am_refl)
      am_refl am_refl am_refl
  obtain ⟨b,ga,_⟩ := am_total w vy.1 a
  refine (hs_exchange_scaled w (rax_rule_of_move w rule).1 move am_star_one uy vy
    (am_one_right w uy.1) ga).trans ?_
  exact ⟨fun h => am_move w ga am_refl am_refl (am_rev (h.resolve_left (am_one_live w))),
    fun m => .inr (am_congr w m ga am_refl am_refl)⟩

/-- A common contact works for every initial point encoding a,
    and every allowed name of the resulting point. -/
theorem hs_signal_step (w : rw_marked Q e o f M D P) (rule : raq_move Q e o Z)
    (xy : ap_value Q e o x y l) (eq : IntrinsicSum Q e l q)
    (hit : Q v y) (prior : hs_exchange Q Z y v u e a) (step : Z x y u t) :
    hs_exchange Q Z y v t e b ↔ am_mul Q e o q a b := by
  obtain ⟨g,vy,_⟩ := ap_total w v y
  obtain ⟨c,uy,_⟩ := ap_total w u y
  obtain ⟨d,ty,_⟩ := ap_total w t y
  have ga := (hs_exchange_axis w rule uy vy).mp prior
  have qc := rmv_read w xy eq (rule.2 step) uy ty
  have live : ¬ SameRow Q g o := fun go =>
    ra_origin w e ((go e).mp ((ap_contact vy).mp hit))
  obtain ⟨j,qg,_⟩ := am_total w (ad_axis w qc) g
  obtain ⟨k,qa,_⟩ := am_total w (ad_axis w qc) a
  have gk := az_exchange w qg (aq_comm w qg vy.1) ga qa qc
  refine (hs_exchange_axis w rule ty vy).trans ?_
  constructor
  · intro gb
    exact am_move w qa am_refl am_refl ((am_cancel w live gk gb).mpr am_refl)
  intro m
  exact am_move w gk am_refl (am_congr w qa m am_refl am_refl) am_refl

theorem hs_signal_iff (w : rw_marked Q e o f M D P) (rule : raq_move Q e o Z)
    (xy : ap_value Q e o x y l) (eq : IntrinsicSum Q e l q) (ra : Aligned Q e a) :
    hs_signal Q e Z x y a b ↔ am_mul Q e o q a b := by
  have blank (oy : Origin Q y) : SameRow Q q e :=
    (an_group w).single ((ag_rows w am_refl (ap_unique w xy (ap_null w oy x)) am_refl).mp eq)
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
  constructor
  · rintro (⟨oy,ab⟩|⟨v,u,t,hit,h,z,g⟩)
    · exact am_move w am_one_left (am_rev (blank oy)) am_refl ab
    exact (hs_signal_step w rule xy eq hit h z).mp g
  intro m
  rcases ag_classify w y with oy|⟨v,yv⟩
  · exact .inl ⟨oy,am_congr w am_one_left m (am_rev (blank oy)) am_refl⟩
  have hit := w.1 _ _ yv
  obtain ⟨g,vy,_⟩ := ap_total w v y
  obtain ⟨u,av,_⟩ := am_total w ra v
  obtain ⟨c,ag,_⟩ := am_total w ra g
  have h := (hs_exchange_axis w rule (ap_linear w vy av ag) vy).mpr (aq_comm w ag vy.1)
  obtain ⟨t,z⟩ := rule.1 x y u
  exact .inr ⟨v,u,t,hit,h,z,(hs_signal_step w rule xy eq hit h z).mpr m⟩

/-- Optional change of orientation after one signal. The unit gives
    the original signal. A quarter turn gives the second measurement. -/
def hs_signal_turn (Q : X → X → Prop) (e o : X) (Z : X → X → X → X → Prop)
    (i x y a b : X) :=
  ∃ t, hs_signal Q e Z x y a t ∧ am_mul Q e o i t b

theorem hs_signal_turn_iff (w : rw_marked Q e o f M D P) (rule : raq_move Q e o Z)
    (xy : ap_value Q e o x y l) (eq : IntrinsicSum Q e l q)
    (iq : am_mul Q e o i q r) (ra : Aligned Q e a) :
    hs_signal_turn Q e o Z i x y a b ↔ am_mul Q e o r a b := by
  constructor
  · rintro ⟨t,h,it⟩
    exact am_compose w iq ((hs_signal_iff w rule xy eq ra).mp h) it
  intro m
  obtain ⟨t,qt,_⟩ := am_total w (an_sum_axis w am_unit xy.1 eq) a
  obtain ⟨v,iv,_⟩ := am_total w (ad_axis w iq) t
  exact ⟨t,(hs_signal_iff w rule xy eq ra).mpr qt,
    am_move w iv am_refl am_refl (am_rev (am_assoc w iq qt m iv))⟩

#print axioms hs_signal
#print axioms hs_exchange_axis
#print axioms hs_signal_step
#print axioms hs_signal_iff
#print axioms hs_signal_turn
#print axioms hs_signal_turn_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
