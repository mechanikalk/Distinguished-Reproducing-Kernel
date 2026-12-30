import QuatAction

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {A B C D₁ E F G H I J K L N R S T U V W Y Z : X}

/-- Ask for an additive correspondence with the same ratio at every
    diagonal. Neither a perpendicular mark nor a second coefficient occurs. -/
def QuatDiagonal (Q : X → X → Prop) (e o a : X) (L : X → X → Prop) : Prop :=
  Aligned Q e a ∧ (∀ x, ∃ u, L x u) ∧
  (∀ x y z u v t, L x u → L y v → IntrinsicSum Q x y z → IntrinsicSum Q u v t → L z t) ∧
  ∀ x u r s, L x u → ap_value Q e o x x r → am_mul Q e o a r s → ap_value Q e o u x s

variable {L₁ L₂ : X → X → Prop}

theorem quat_diagonal (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (rb : Aligned Q e b) : QuatDiagonal Q e o a (QuatAct Q e o f a b) := by
  refine ⟨ra,quat_act_total w ra rb,fun _ _ _ _ _ _ => quat_act_add w,?_⟩
  rintro x u r s ⟨t,p,q,xt,ax,bt,pq⟩ xx ar
  have tx := ap_swap w (xt (wa_self w x)) am_star_zero
  exact ap_add w (ap_linear w xx ax ar) (ap_linear w tx bt (am_zero_right w rb))
    pq ((an_group w).reversible.toProbeSum.zero (ra_origin w) s).2

theorem quat_same_diag (w : rw_marked Q e o f M D P)
    (h : QuatDiagonal Q e o a L₁) (j : QuatDiagonal Q e o a L₂)
    (xu : L₁ x u) (xv : L₂ x v) (ux : ap_value Q e o u x p) : ap_value Q e o v x p := by
  obtain ⟨r,xx,_⟩ := ap_total w x x
  obtain ⟨s,ar,_⟩ := am_total w h.1 r
  exact ap_compat w (j.2.2.2 _ _ _ _ xv xx ar) am_refl am_refl
    (ap_unique w (h.2.2.2 _ _ _ _ xu xx ar) ux)

/-- If the two correspondences meet at y, compare the diagonals of x
    and x+y. Cancelling the common terms gives the probe against y. -/
theorem quat_cross (w : rw_marked Q e o f M D P)
    (h : QuatDiagonal Q e o a L₁) (j : QuatDiagonal Q e o a L₂)
    (yu : L₁ y t) (yv : L₂ y t) (xu : L₁ x u) (xv : L₂ x v)
    (uy : ap_value Q e o u y p) : ap_value Q e o v y p := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨z,xy⟩ := plus x y
  obtain ⟨i,tu⟩ := plus t u
  obtain ⟨l,tv⟩ := plus t v
  have zi := h.2.2.1 _ _ _ _ _ _ xu yu xy (an_swap w tu)
  have zl := j.2.2.1 _ _ _ _ _ _ xv yv xy (an_swap w tv)
  obtain ⟨m,tz,_⟩ := ap_total w t z
  obtain ⟨n,ux,_⟩ := ap_total w u x
  have vx := quat_same_diag w h j xu xv ux
  obtain ⟨q,vy,_⟩ := ap_total w v y
  obtain ⟨r,np⟩ := plus n p
  obtain ⟨s,nq⟩ := plus n q
  obtain ⟨g,mr⟩ := plus m r
  obtain ⟨k,ms⟩ := plus m s
  have iz := ap_add w tz (ah_add_right w ux uy xy np) tu mr
  have lz := ap_add w tz (ah_add_right w vx vy xy nq) tv ms
  have gk := ap_unique w (quat_same_diag w h j zi zl iz) lz
  exact ap_compat w vy am_refl am_refl (am_rev (law.cancel np nq (law.cancel mr ms gk)))

/-- At e the diagonal and the probe against f suffice. Then both
    probes work at every x. No uniqueness of the candidate was assumed. -/
theorem quat_compare (w : rw_marked Q e o f M D P)
    (h : QuatDiagonal Q e o a L₁) (rb : Aligned Q e b)
    (fy : L₁ f y) (act : QuatAct Q e o f a b f y)
    (xu : L₁ x u) (xv : QuatAct Q e o f a b x v) : SameRow Q u v := by
  have j := quat_diagonal w h.1 rb
  have ne : ¬ Origin Q e := fun z => am_one_live w ((am_is_zero w).mp z)
  obtain ⟨p,ep⟩ := h.2.1 e
  obtain ⟨q,eq⟩ := j.2.1 e
  obtain ⟨r,pe,_⟩ := ap_total w p e
  obtain ⟨s,pf,_⟩ := ap_total w p f
  have pq := av_separate w (ap_equal w ne pe (quat_same_diag w h j ep eq pe))
    (ap_equal w (af_live w) pf (quat_cross w h j fy act ep eq pf))
  have ep' := quat_act_move w eq am_refl am_refl am_refl (am_rev pq)
  obtain ⟨g,ue,_⟩ := ap_total w u e
  obtain ⟨k,uf,_⟩ := ap_total w u f
  exact av_separate w (ap_equal w ne ue (quat_cross w h j ep ep' xu xv ue))
    (ap_equal w (af_live w) uf (quat_cross w h j fy act xu xv uf))

/-- Determine the operator family without choosing a perpendicular
    direction in the question. Equality is pointwise in both names. -/
theorem quat_diagonal_iff (w : rw_marked Q e o f M D P) :
    QuatDiagonal Q e o a L₁ ↔ Aligned Q e a ∧
      ∃ b, Aligned Q e b ∧ ∀ x y, L₁ x y ↔ QuatAct Q e o f a b x y := by
  constructor
  · intro h
    obtain ⟨y,fy⟩ := h.2.1 f
    obtain ⟨c,b,_,rb,act⟩ := quat_realize w y
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    have ff := (ap_coordinates w (zero f).1 am_one_left (am_null w)).2
    have ca := ap_unique w (quat_read w act).2 (h.2.2.2 _ _ _ _ fy ff (am_one_right w h.1))
    have mark := quat_act_move w act ca am_refl am_refl am_refl
    have agree := fun {x u v} (xu : L₁ x u) (xv : QuatAct Q e o f a b x v) =>
      quat_compare w h rb fy mark xu xv
    obtain ⟨t,ot⟩ := h.2.1 o
    have oo : QuatJ Q e o f o o :=
      fun hit => quat_j_scale w (quat_j_mark w) am_star_zero am_zero_left am_zero_left hit
    have to' := agree ot ⟨o,o,o,oo,am_zero_right w h.1,am_zero_right w rb,(zero o).1⟩
    refine ⟨h.1,b,rb,?_⟩
    intro x u
    constructor
    · intro xu
      obtain ⟨v,xv⟩ := quat_act_total w h.1 rb x
      exact quat_act_move w xv am_refl am_refl am_refl (am_rev (agree xu xv))
    intro xu
    obtain ⟨v,xv⟩ := h.2.1 x
    exact h.2.2.1 _ _ _ _ _ _ xv ot (zero x).2
      ((ag_rows w (agree xv xu) to' am_refl).mpr (zero u).2)
  rintro ⟨ra,b,rb,eq⟩
  have j := quat_diagonal w ra rb
  refine ⟨ra,?_,?_,?_⟩
  · intro x
    obtain ⟨y,xy⟩ := j.2.1 x
    exact ⟨y,(eq x y).mpr xy⟩
  · exact fun x y z u v t xu yv xy uv =>
      (eq z t).mpr (quat_act_add w ((eq x u).mp xu) ((eq y v).mp yv) xy uv)
  exact fun x u r s xu => j.2.2.2 x u r s ((eq x u).mp xu)

#print axioms QuatDiagonal
#print axioms quat_diagonal
#print axioms quat_same_diag
#print axioms quat_cross
#print axioms quat_compare
#print axioms quat_diagonal_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
