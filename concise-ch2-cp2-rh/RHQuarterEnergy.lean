import RHIntervalReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {g h : X}

/-- The contribution of one row of the bidiagonal map. -/
def QuarterEdge (Q : X → X → Prop) (e o d x y s : X) :=
  ∃ a b, am_mul Q e o d x a ∧ IntrinsicSum Q a y b ∧ NormAt Q e o b s

def QuarterPair (Q : X → X → Prop) (e o i d h x y t : X) :=
  ∃ a b u, QuarterEdge Q e o d x y a ∧ am_mul Q e o i x u ∧
    QuarterEdge Q e o h y u b ∧ IntrinsicSum Q a b t

theorem quarter_edge_total (w : rw_marked Q e o f M D P)
    (dd : am_star Q e o d d) (rx : Aligned Q e x) (ry : Aligned Q e y) :
    ∃ t, QuarterEdge Q e o d x y t := by
  obtain ⟨a,dx,_⟩ := am_total w (am_star_axis w dd) x
  obtain ⟨b,ay⟩ := (an_group w).reversible.toProbeSum.total a y
  obtain ⟨t,bt⟩ := scalar_norm w (an_sum_axis w (am_closed w dx rx) ry ay)
  exact ⟨t,a,b,dx,ay,bt⟩

theorem quarter_edge_square (w : rw_marked Q e o f M D P)
    (edge : QuarterEdge Q e o d x y t) : ro_real_square Q e o t := by
  obtain ⟨_,_,_,_,_,bc,bt⟩ := edge
  exact rr_norm w bc bt

theorem quarter_edge_zero (w : rw_marked Q e o f M D P)
    (edge : QuarterEdge Q e o d x y t) (xo : SameRow Q x o) (yo : SameRow Q y o) :
    SameRow Q t o := by
  obtain ⟨_,_,dx,ay,bt⟩ := edge
  exact (norm_zero w bt).mpr (am_trans (am_rev ((rc_add_zero w yo).mp ay))
    ((am_zero w dx).mpr (.inr xo)))

/-- A vanishing row sends a real multiple of the initial coordinate
    to another real multiple. No inverse of the row coefficient is used. -/
theorem quarter_propagate (w : rw_marked Q e o f M D P)
    (dd : am_star Q e o d d) (rr : am_star Q e o r r) (rx : am_mul Q e o r x y)
    (edge : QuarterEdge Q e o d y z t) (null : SameRow Q t o) :
    ∃ p, am_star Q e o p p ∧ am_mul Q e o p x z := by
  obtain ⟨a,b,dy,az,bt⟩ := edge
  have az' := (ag_rows w am_refl am_refl ((norm_zero w bt).mp null)).mp az
  obtain ⟨c,dr,_⟩ := am_total w (am_star_axis w dd) r
  have cc := ac_star_product w dd rr dr dr
  obtain ⟨p,cp⟩ := (an_group w).reversible.onto c o
  have pp := ro_difference w cc am_star_zero cp
  obtain ⟨q,px,_⟩ := am_total w (am_star_axis w pp) x
  have aq := ad_right w (an_group w) cp (am_compose w dr rx dy) px am_zero_left
  exact ⟨p,pp,am_move w px am_refl am_refl (an_unique w aq az')⟩

/-- A real multiple and the quarter-turn can agree on a column
    only when that column vanishes. -/
theorem quarter_separate (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (pp : am_star Q e o p p)
    (px : am_mul Q e o p x z) (ix : am_mul Q e o i x z) : SameRow Q x o := by
  have g := an_group w
  obtain ⟨d,pd⟩ := g.reversible.onto p i
  have rd := az_diff_axis w (am_star_axis w pp) (turn_axis w hi) pd
  obtain ⟨a,dx,_⟩ := am_total w rd x
  have ao := g.cancel (ad_right w g pd px dx ix) (g.reversible.toProbeSum.zero g.origin z).2 am_refl
  rcases (am_zero w dx).mp ao with dz|xz
  · have pi := (rc_add_zero w dz).mp pd
    obtain ⟨_,en,ii⟩ := hi
    exact False.elim (an_no_real_root w en ii (am_star_move w pp pi pi))
  exact xz

theorem quarter_pair_total (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (dd : am_star Q e o d d) (hh : am_star Q e o h h)
    (rx : Aligned Q e x) (ry : Aligned Q e y) :
    ∃ t, QuarterPair Q e o i d h x y t := by
  obtain ⟨a,first⟩ := quarter_edge_total w dd rx ry
  obtain ⟨u,ix,_⟩ := am_total w (turn_axis w hi) x
  obtain ⟨b,last⟩ := quarter_edge_total w hh ry (am_closed w ix rx)
  obtain ⟨t,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨t,a,b,u,first,ix,last,ab⟩

/-- Strict positivity of |d x + y|² + |h y + i x|² away from the
    zero vector, even for zero or negative real d,h. -/
theorem quarter_pair (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (dd : am_star Q e o d d) (hh : am_star Q e o h h)
    (pair : QuarterPair Q e o i d h x y t) :
    ro_real_square Q e o t ∧ (t = o ↔ x = o ∧ y = o) := by
  obtain ⟨a,b,u,first,ix,last,ab⟩ := pair
  have pa := quarter_edge_square w first
  have pb := quarter_edge_square w last
  have exact0 {k : X} (ko : SameRow Q k o) := pin (rw_exact pin (am_null w)) ko
  refine ⟨ro_add w pa pb ab,?_,?_⟩
  · intro eq
    obtain ⟨ao,bo⟩ := ro_proper w pa pb (eq ▸ ab)
    obtain ⟨r,rr,rx⟩ := quarter_propagate w dd am_star_one am_one_left first ao
    obtain ⟨p,pp,px⟩ := quarter_propagate w hh rr rx last bo
    have xo := quarter_separate w hi pp px ix
    exact ⟨exact0 xo,exact0 ((am_zero w rx).mpr (.inr xo))⟩
  rintro ⟨xo,yo⟩
  subst x
  subst y
  have ao := quarter_edge_zero w first am_refl am_refl
  have bo := quarter_edge_zero w last am_refl ((am_zero w ix).mpr (.inr am_refl))
  exact exact0 (am_trans (am_rev ((rc_add_zero w bo).mp ab)) ao)

#print axioms QuarterEdge
#print axioms QuarterPair
#print axioms quarter_edge_total
#print axioms quarter_edge_square
#print axioms quarter_edge_zero
#print axioms quarter_propagate
#print axioms quarter_separate
#print axioms quarter_pair_total
#print axioms quarter_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
