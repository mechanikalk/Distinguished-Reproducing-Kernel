import SignedIncidence
import ReturnOrderCone

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}

/-- A minor vanishes when its two products have a common output row. -/
theorem hp_balance (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r) :
    SameRow Q r o ↔ ∃ p, am_mul Q e o a y p ∧ am_mul Q e o b x p := by
  obtain ⟨p,q,ay,bx,sum⟩ := h
  have g := an_group w
  have qo := (g.reversible.toProbeSum.zero g.origin q).2
  constructor
  · intro z
    have pq := g.single ((ag_rows w am_refl z am_refl).mp sum) qo
    exact ⟨q,am_move w ay am_refl am_refl pq,bx⟩
  rintro ⟨u,au,bu⟩
  have pu := am_congr w ay au am_refl am_refl
  have qu := am_congr w bx bu am_refl am_refl
  exact g.cancel sum qo (am_trans pu (am_rev qu))

theorem hp_pivot (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o)
    (ka : am_mul Q e o k a x) (ay : am_mul Q e o a y p) (bx : am_mul Q e o b x p) :
    am_mul Q e o k b y := by
  obtain ⟨t,kt,_⟩ := am_total w (ad_axis w ka) b
  obtain ⟨u,au,_⟩ := am_total w ra t
  have xb := am_compose w (aq_comm w ka ra) kt au
  have up := am_congr w xb (aq_comm w bx (am_closed w ka ra)) am_refl am_refl
  exact am_move w kt am_refl am_refl ((am_cancel w na au ay).mpr up)

theorem hp_multiple (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (ka : am_mul Q e o k a x) (kb : am_mul Q e o k b y)
    (h : hp_minor Q e o a b x y r) : SameRow Q r o := by
  obtain ⟨p,ay,_⟩ := am_total w ra y
  have xb := am_compose w (aq_comm w ka ra) kb ay
  apply (hp_balance w h).mpr
  obtain ⟨_,_,_,bx,_⟩ := h
  exact ⟨p,ay,aq_comm w xb (ad_axis w bx)⟩

theorem hp_blank (w : rw_marked Q e o f M D P)
    (na : SameRow Q a o) (nb : SameRow Q b o) (h : hp_minor Q e o a b x y r) :
    SameRow Q r o :=
  (hp_balance w h).mpr ⟨o,.inl ⟨na,am_refl⟩,.inl ⟨nb,am_refl⟩⟩

/-- Any nonzero coordinate suffices as a pivot. The disjunction includes
    the case in which the entire first triple is zero. -/
theorem hp_dependence (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B) (h : hp_wedge Q e o A B C) :
    hp_same Q C (o,o,o) ↔ hp_same Q A (o,o,o) ∨
      ∃ k, am_mul Q e o k A.1 B.1 ∧ am_mul Q e o k A.2.1 B.2.1 ∧
        am_mul Q e o k A.2.2 B.2.2 := by
  constructor
  · intro z
    obtain ⟨p,bz,cy⟩ := (hp_balance w h.1).mp z.1
    obtain ⟨q,cx,az⟩ := (hp_balance w h.2.1).mp z.2.1
    obtain ⟨r,ay,bx⟩ := (hp_balance w h.2.2).mp z.2.2
    rcases ro_cases w A.1 with a0|na
    · rcases ro_cases w A.2.1 with b0|nb
      · rcases ro_cases w A.2.2 with c0|nc
        · exact .inl ⟨a0,b0,c0⟩
        obtain ⟨k,kc⟩ := ap_divide w ha.2.2 hb.2.2 nc
        exact .inr ⟨k,hp_pivot w ha.2.2 nc kc cx az,hp_pivot w ha.2.2 nc kc cy bz,kc⟩
      obtain ⟨k,kb⟩ := ap_divide w ha.2.1 hb.2.1 nb
      exact .inr ⟨k,hp_pivot w ha.2.1 nb kb bx ay,kb,hp_pivot w ha.2.1 nb kb bz cy⟩
    obtain ⟨k,ka⟩ := ap_divide w ha.1 hb.1 na
    exact .inr ⟨k,ka,hp_pivot w ha.1 na ka ay bx,hp_pivot w ha.1 na ka az cx⟩
  rintro (zero|⟨_,ka,kb,kc⟩)
  · exact ⟨hp_blank w zero.2.1 zero.2.2 h.1,hp_blank w zero.2.2 zero.1 h.2.1,
      hp_blank w zero.1 zero.2.1 h.2.2⟩
  exact ⟨hp_multiple w ha.2.1 kb kc h.1,hp_multiple w ha.2.2 kc ka h.2.1,
    hp_multiple w ha.1 ka kb h.2.2⟩

#print axioms hp_balance
#print axioms hp_pivot
#print axioms hp_multiple
#print axioms hp_blank
#print axioms hp_dependence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
