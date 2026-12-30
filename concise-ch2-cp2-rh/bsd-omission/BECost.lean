import BEShort
import BEScan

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- If d+2=p, the two earlier terms cost (d+1)r. With one
    further square for the output, this fits in p times the new
    radius s. We may even drop from s+1 to s when s reaches p. -/
theorem be_cost (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e b) (db : IntrinsicSum Q d b p)
    (hd : rc_count Q e o d) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (step : SameRow Q r s ∨ (IntrinsicSum Q s e r ∧ Within Q e o p s))
    (dr : am_mul Q e o d r x) (ex : IntrinsicSum Q e x y)
    (yr : IntrinsicSum Q y r z) (ps : am_mul Q e o p s t) :
    Within Q e o z t := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨q,de⟩ := plus d e
  have qe := defect_assoc w de two db
  have hq := rc_succ hd de
  obtain ⟨a,_,qr⟩ := cd_mul w hq hr
  have xr := ad_right w grp de dr am_one_left qr
  have ea := az_rotate w ex xr yr
  rcases step with rs|⟨se,⟨v,hv,pv⟩⟩
  · have ar := ad_right w grp qe qr am_one_left
      (am_move w ps am_refl (am_rev rs) am_refl)
    obtain ⟨v,hv,ev⟩ := be_pos w hr nr
    exact ⟨v,hv,defect_assoc w (an_swap w ea) ev ar⟩
  obtain ⟨l,qs,_⟩ := am_total w (cd_axis w hq) s
  have lq := ag_distrib w se qs (am_one_right w (cd_axis w hq)) qr
  have ls := ad_right w grp qe qs am_one_left ps
  have lp := az_rotate w lq qe (an_swap w ea)
  exact ⟨v,hv,defect_assoc w lp pv ls⟩

theorem be_tight (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (hd : rc_count Q e o d)
    (two : IntrinsicSum Q e e b) (db : IntrinsicSum Q d b p) (box : Box Q e o a d)
    (hk : rc_count Q e o k) (pk : am_mul Q e o p k j) (pj : am_mul Q e o p j l)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (hs : rc_count Q e o s)
    (step : SameRow Q r s ∨ (IntrinsicSum Q s e r ∧ Within Q e o p s))
    (hn : rc_count Q e o n) (hx : Whole Q e o x)
    (eq : BEEq Q e o p a x y z t) (small : BEBox Q e o j e n t)
    (old : BEBox Q e o j r n y) (prev : BEBox Q e o l r n z) :
    BEBox Q e o k s n x := by
  obtain ⟨u,v,h,pz,ay,xu,tv⟩ := eq
  have hj := count_mul w hp hk pk
  obtain ⟨i,hi,dr⟩ := cd_mul w hd hr
  obtain ⟨g,eg⟩ := (an_group w).reversible.toProbeSum.total e i
  obtain ⟨c,gc⟩ := (an_group w).reversible.toProbeSum.total g r
  obtain ⟨m,_,ps⟩ := cd_mul w hp hs
  have mid := be_add w hj (count_one w) hi small (be_times w box ay dr old) tv eg
  have diff := be_diff w hj (count_add w (count_one w) hi eg) hr mid
    (be_factor w hj pj pz prev) xu gc
  exact be_reduce w hp np hk hs hn hx pk ps
    (be_more w hn (be_cost w two db hd hr nr step dr eg gc ps) diff)

#print axioms be_cost
#print axioms be_tight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
