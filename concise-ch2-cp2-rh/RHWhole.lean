import Arithmetic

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

/-- Signed counts on the recovered axis. The two signs share zero. -/
def Whole (Q : X → X → Prop) (e o x : X) : Prop :=
  rc_count Q e o x ∨ ∃ n, rc_count Q e o n ∧ IntrinsicSum Q n x o

/-- Count arithmetic adapted from ReturnOrderCount to the modular suppliers. -/
theorem count_move (w : rw_marked Q e o f M D P) (h : rc_count Q e o a)
    (r : SameRow Q a b) : rc_count Q e o b := by
  rcases rc_cases h with ao|⟨x,hx,s⟩
  · exact rc_null (am_trans (am_rev r) ao)
  exact rc_succ hx ((ag_rows w am_refl am_refl r).mp s)

theorem count_one (w : rw_marked Q e o f M D P) : rc_count Q e o e :=
  rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)

theorem count_add (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) (s : IntrinsicSum Q x y z) : rc_count Q e o z := by
  refine rc_induct hy (fun b => ∀ u, IntrinsicSum Q x b u → rc_count Q e o u) ?_ ?_ z s
  · exact fun _ ao _ xu => count_move w hx ((rc_add_zero w ao).mp xu)
  intro a b _ ih step u xu
  obtain ⟨v,xv⟩ := (an_group w).reversible.toProbeSum.total x a
  exact rc_succ (ih v xv) ((rc_add_step w step xv).mp xu)

theorem count_mul (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) (m : am_mul Q e o x y z) : rc_count Q e o z := by
  have rx := ad_axis w m
  refine rc_induct hy (fun b => ∀ u, am_mul Q e o x b u → rc_count Q e o u) ?_ ?_ z m
  · exact fun _ ao _ n => rc_null ((am_zero w n).mpr (.inr ao))
  intro a b _ ih step u n
  obtain ⟨v,xv,_⟩ := am_total w rx a
  exact count_add w (ih v xv) hx (ag_distrib w step xv (am_one_right w rx) n)

theorem whole_real (w : rw_marked Q e o f M D P) (hx : Whole Q e o x) :
    am_star Q e o x x := by
  rcases hx with h|⟨a,h,ax⟩
  · exact rc_self w h
  exact ro_difference w (rc_self w h) am_star_zero ax

theorem whole_neg (w : rw_marked Q e o f M D P) (hx : Whole Q e o x)
    (xy : IntrinsicSum Q x y o) : Whole Q e o y := by
  rcases hx with h|⟨a,h,ax⟩
  · exact .inr ⟨x,h,xy⟩
  exact .inl (count_move w h (an_unique w (an_swap w ax) xy))

theorem whole_sub (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (ha : rc_count Q e o a) (ay : IntrinsicSum Q a y o) (xy : IntrinsicSum Q x y z) :
    Whole Q e o z := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  rcases rc_distance w hx ha with ⟨d,hd,xd|ad⟩
  · exact .inr ⟨d,hd,raq_medial w (an_swap w xd) (zero y).1 (zero d).2 xy ay⟩
  exact .inl (count_move w hd (g.single (ro_back w (an_swap w ad) ay) xy))

theorem whole_add (w : rw_marked Q e o f M D P) (hx : Whole Q e o x)
    (hy : Whole Q e o y) (xy : IntrinsicSum Q x y z) : Whole Q e o z := by
  rcases hx with h|⟨a,h,ax⟩ <;> rcases hy with k|⟨b,k,by'⟩
  · exact .inl (count_add w h k xy)
  · exact whole_sub w h k by' xy
  · exact whole_sub w k h ax (an_swap w xy)
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact .inr ⟨c,count_add w h k ab,raq_neg_add w ax by' ab xy⟩

theorem whole_times_count (w : rw_marked Q e o f M D P) (hx : Whole Q e o x)
    (hy : rc_count Q e o y) (xy : am_mul Q e o x y z) : Whole Q e o z := by
  rcases hx with h|⟨a,h,ax⟩
  · exact .inl (count_mul w h hy xy)
  obtain ⟨p,ap,_⟩ := am_total w (am_star_axis w (rc_self w h)) y
  exact .inr ⟨p,count_mul w h hy ap,ad_right w (an_group w) ax ap xy am_zero_left⟩

theorem whole_mul (w : rw_marked Q e o f M D P) (hx : Whole Q e o x)
    (hy : Whole Q e o y) (xy : am_mul Q e o x y z) : Whole Q e o z := by
  rcases hy with h|⟨a,h,ay⟩
  · exact whole_times_count w hx h xy
  have rx := ad_axis w xy
  obtain ⟨p,xp,_⟩ := am_total w rx a
  exact whole_neg w (whole_times_count w hx h xp) (ag_distrib w ay xp xy (am_zero_right w rx))

theorem whole_square (w : rw_marked Q e o f M D P) (hx : Whole Q e o x)
    (xx : am_mul Q e o x x z) : rc_count Q e o z := by
  rcases hx with h|⟨a,h,ax⟩
  · exact count_mul w h h xx
  have ra := am_star_axis w (rc_self w h)
  obtain ⟨p,aa,_⟩ := am_total w ra a
  obtain ⟨q,aq,_⟩ := am_total w ra x
  have pq := ag_distrib w ax aa aq (am_zero_right w ra)
  have qz := ad_right w (an_group w) ax aq xx am_zero_left
  exact count_move w (count_mul w h h aa) (an_unique w (an_swap w pq) qz)

/-- If two internal counts sum to one, one of them vanishes. -/
theorem count_partition (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) (xy : IntrinsicSum Q x y e) :
    (SameRow Q x o ∧ SameRow Q y e) ∨ (SameRow Q x e ∧ SameRow Q y o) := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  rcases rc_cases hx with xo|⟨a,ha,ax⟩
  · exact .inl ⟨xo,(rc_add_zero w xo).mp (an_swap w xy)⟩
  obtain ⟨b,ya⟩ := g.reversible.toProbeSum.total y a
  have bo := rc_injective w ((rc_add_step w ax ya).mp (an_swap w xy)) (zero e).1 am_refl
  have s := (ag_rows w am_refl am_refl bo).mp ya
  obtain ⟨yo,ao⟩ := ro_proper w (roc_nonnegative w hy) (roc_nonnegative w ha) s
  exact .inr ⟨am_rev ((rc_add_zero w ao).mp (an_swap w ax)),yo⟩

#print axioms count_move
#print axioms count_one
#print axioms count_add
#print axioms count_mul
#print axioms whole_real
#print axioms whole_neg
#print axioms whole_sub
#print axioms whole_add
#print axioms whole_times_count
#print axioms whole_mul
#print axioms whole_square
#print axioms count_partition
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
