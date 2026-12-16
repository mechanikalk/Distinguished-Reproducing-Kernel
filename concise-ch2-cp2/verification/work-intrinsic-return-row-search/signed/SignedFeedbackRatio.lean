import SignedFeedback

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

/-- Follow a contact through successive displacements. The evaluation
    against y retains its initial factor g throughout the run. -/
theorem hs_follow_power (w : rw_marked Q e o f M D P)
    (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x x') (xy : ap_value Q e o x' y a) (eq : IntrinsicSum Q e a q)
    (vy : ap_value Q e o v y g) (run : hs_follow Q e o (Z x y) v I d u) :
    ∃ z c, rpow_at Q e o q d z ∧ ap_value Q e o u y c ∧ am_mul Q e o g z c := by
  have rq := an_sum_axis w am_unit xy.1 eq
  refine run (fun _ i t => ∃ z c, rpow_at Q e o q i z ∧
    ap_value Q e o t y c ∧ am_mul Q e o g z c) ?_ ?_
  · intro i io
    exact ⟨e,g,rpow_null rq io am_refl,vy,am_one_right w vy.1⟩
  rintro A B i j s t ⟨z,c,iz,sy,gz⟩ _ ij st
  obtain ⟨b,ty,_⟩ := ap_total w t y
  obtain ⟨l,qz,_⟩ := am_total w rq z
  obtain ⟨m,qg,_⟩ := am_total w rq g
  have qc := rmv_read w xy eq (move rx st) sy ty
  exact ⟨l,b,rpow_succ iz ij qz,ty,az_exchange w qg (aq_comm w qg vy.1) gz qz qc⟩

/-- The contact weight cancels exactly. No division by the
    final reading is needed, even when the response collapses. -/
theorem hs_exchange_ratio (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z)
    (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rr : am_star Q e o r r) (hit : Q v y)
    (uy : ap_value Q e o u y c) (vy : ap_value Q e o v y g)
    (gz : am_mul Q e o g z c) :
    hs_exchange Q Z y v u a b ↔ SameRow Q r o ∨ am_mul Q e o z a b := by
  have live : ¬ SameRow Q g o := fun go =>
    ra_origin w e ((go e).mp ((ap_contact vy).mp hit))
  obtain ⟨l,ca,_⟩ := am_total w uy.1 a
  obtain ⟨k,gb,_⟩ := am_total w vy.1 b
  refine (hs_exchange_scaled w p move rr uy vy ca gb).trans ?_
  have rz : Aligned Q e z := by
    obtain ⟨j,rj,_,_,_,jg,_⟩ := am_inverse w vy.1 live
    obtain ⟨t,jc,_⟩ := am_total w rj c
    have ez := am_compose w jg gz jc
    exact am_along (am_closed w jc uy.1) (am_congr w ez am_one_left am_refl am_refl)
  constructor
  · rintro (ro|lk)
    · exact .inl ro
    obtain ⟨d,za,_⟩ := am_total w rz a
    obtain ⟨t,gd,_⟩ := am_total w vy.1 d
    have tl := am_congr w (am_compose w gz za gd) ca am_refl am_refl
    have db := (am_cancel w live gd gb).mpr (am_trans tl lk)
    exact .inr (am_move w za am_refl am_refl db)
  exact fun h => h.imp id (fun za =>
    am_congr w ca (am_compose w gz za gb) am_refl am_refl)

theorem hs_follow_result (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z)
    (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rr : am_star Q e o r r) (rx : am_mul Q e o r x x')
    (value : ac_compact Q e o x' y z) (hit : Q v y)
    (run : hs_follow Q e o (Z x y) v I d u) (terminal : rd_terminal Q e o d) :
    hs_exchange Q Z y v u a b ↔ SameRow Q r o ∨ am_mul Q e o z a b := by
  obtain ⟨s,xy,q,l,eq,qq,ql⟩ := value
  obtain ⟨g,vy,_⟩ := ap_total w v y
  obtain ⟨h,c,pow,uy,gh⟩ := hs_follow_power w move rx xy eq vy run
  obtain ⟨i,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨j,ie⟩ := (an_group w).reversible.toProbeSum.total i e
  have target := rpow_succ (rpow_succ (rpow_one w (ad_axis w qq)) ee qq) ie ql
  have hz := rpow_congr w pow target am_refl ((rd_terminal_iff w ee ie).mp terminal)
  exact hs_exchange_ratio w p move rr hit uy vy (am_move w gh am_refl hz am_refl)

theorem hs_feedback_live (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z)
    (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rr : am_star Q e o r r) (rx : am_mul Q e o r x x')
    (value : ac_compact Q e o x' y z) (nz : ¬ SameRow Q r o) :
    hs_feedback Q e o Z x y a b ↔ am_mul Q e o z a b := by
  have blank (oy : Origin Q y) : SameRow Q z e :=
    ac_compact_unique w value (ac_unit w (ap_null w oy x')).1
  constructor
  · rintro (⟨oy,ab⟩|⟨v,I,d,u,hit,run,terminal,h⟩)
    · exact am_move w am_one_left (am_rev (blank oy)) am_refl ab
    exact ((hs_follow_result w p move rr rx value hit run terminal).mp h).resolve_left nz
  intro m
  rcases ag_classify w y with oy|⟨v,yv⟩
  · exact .inl ⟨oy,am_congr w am_one_left m (am_rev (blank oy)) am_refl⟩
  obtain ⟨I,d,u,run,terminal⟩ := hs_follow_terminal w (p.1 x y) v
  have hit := w.1 _ _ yv
  exact .inr ⟨v,I,d,u,hit,run,terminal,(hs_follow_result w p move rr rx value hit run terminal).mpr (.inr m)⟩

theorem hs_feedback_still (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z)
    (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rr : am_star Q e o r r) (ro : SameRow Q r o) (x y a : X) :
    hs_feedback Q e o Z x y a a := by
  rcases ag_classify w y with oy|⟨v,yv⟩
  · exact .inl ⟨oy,am_refl⟩
  obtain ⟨x',rx,_⟩ := am_total w (am_star_axis w rr) x
  obtain ⟨z,h,_⟩ := (ac_total w x' y).1
  obtain ⟨I,d,u,run,terminal⟩ := hs_follow_terminal w (p.1 x y) v
  have hit := w.1 _ _ yv
  exact .inr ⟨v,I,d,u,hit,run,terminal,(hs_follow_result w p move rr rx h hit run terminal).mpr (.inl ro)⟩

#print axioms hs_follow_power
#print axioms hs_exchange_ratio
#print axioms hs_follow_result
#print axioms hs_feedback_live
#print axioms hs_feedback_still
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
