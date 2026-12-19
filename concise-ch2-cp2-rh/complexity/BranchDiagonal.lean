import BranchCount

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {p q : X}

/-- The diagonal of the square is the square of the diagonal. -/
theorem branch_diag_square (w : rw_marked Q e o f M D P) (aa : am_mul Q e o a a x)
    (ha : ap_value Q e o a a p) (hx : ap_value Q e o x x u) :
    am_mul Q e o p p u := by
  have ax := ad_axis w aa
  obtain ⟨b,ab,star,_⟩ := am_star_total w ax
  obtain ⟨m,mul,_⟩ := am_total w ax b
  have am := am_closed w mul ab
  have diag := aq_norm w (ap_scalar w am_unit) (am_one_right w ax) star mul (am_one_right w am)
  obtain ⟨z,mp,_⟩ := am_total w am p
  exact am_move w mp (ap_unique w diag ha) am_refl (ap_unique w (aq_norm w ha aa star mul mp) hx)

/-- On a diagonal, the opposite alternative cannot give a distinct
    reading. This works in both directions, including the zero case. -/
theorem branch_diag_step (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a x) (bb : am_mul Q e o b b y)
    (ha : ap_value Q e o a a p) (hb : ap_value Q e o b b q)
    (hx : ap_value Q e o x x u) (hy : ap_value Q e o y y v) :
    SameRow Q p q ↔ SameRow Q u v := by
  have pp := branch_diag_square w aa ha hx
  have qq := branch_diag_square w bb hb hy
  refine ⟨fun h => am_congr w pp qq h h,?_⟩
  intro h
  rcases rr_square_split w (am_move w pp am_refl am_refl h) qq with same|neg
  · exact same
  have z := ro_proper w (ro_diag w ha) (ro_diag w hb) neg
  exact am_trans z.1 (am_rev z.2)

/-- At every depth the diagonal comparisons of terminal rows agree
    exactly when those of the starting rows agree. -/
theorem branch_diagonal (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (power : rpow_at Q e o t n d) :
    ∀ a b x y p q u v, Aligned Q e a → Aligned Q e b →
      rpow_at Q e o a d x → rpow_at Q e o b d y →
      ap_value Q e o a a p → ap_value Q e o b b q →
      ap_value Q e o x x u → ap_value Q e o y y v →
      (SameRow Q p q ↔ SameRow Q u v) := by
  refine rpow_induct power (fun _ m => ∀ a b x y p q u v, Aligned Q e a → Aligned Q e b →
    rpow_at Q e o a m x → rpow_at Q e o b m y →
    ap_value Q e o a a p → ap_value Q e o b b q →
    ap_value Q e o x x u → ap_value Q e o y y v →
    (SameRow Q p q ↔ SameRow Q u v)) ?_ ?_
  · intro _ m _ me a b x y p q u v ra rb ax by' ha hb hx hy
    have xa := rpow_congr w ax (rpow_one w ra) am_refl me
    have yb := rpow_congr w by' (rpow_one w rb) am_refl me
    have up := ap_unique w (ap_compat w hx xa xa am_refl) ha
    have vq := ap_unique w (ap_compat w hy yb yb am_refl) hb
    exact ⟨fun h => am_trans up (am_trans h (am_rev vq)),
      fun h => am_trans (am_rev up) (am_trans h vq)⟩
  intro i j k m prev ih _ twice a b x y p q u v ra rb ax by' ha hb hx hy
  have kk := ad_right w (an_group w) two am_one_left am_one_left twice
  have hk := (branch_count w two prev).1
  obtain ⟨c,_,ac,_⟩ := rpow_total w ra hk
  obtain ⟨l,_,bl,_⟩ := rpow_total w rb hk
  obtain ⟨r,hc,_⟩ := ap_total w c c
  obtain ⟨s,hl,_⟩ := ap_total w l l
  exact (ih a b c l p q r s ra rb ac bl ha hb hc hl).trans
    (branch_diag_step w ((rpow_add_iff w ac ac kk).mp ax)
      ((rpow_add_iff w bl bl kk).mp by') hc hl hx hy)

#print axioms branch_diag_square
#print axioms branch_diag_step
#print axioms branch_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
