import RHWhole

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

/-- A square root of minus one. The geometry supplies a witness. -/
def Turn (Q : X → X → Prop) (e o i : X) : Prop :=
  ∃ n, IntrinsicSum Q e n o ∧ am_mul Q e o i i n

/-- The additive lattice spanned by the unit and one quarter turn. -/
def Gaussian (Q : X → X → Prop) (e o i z : X) : Prop :=
  ∃ x y u, Whole Q e o x ∧ Whole Q e o y ∧
    am_mul Q e o i y u ∧ IntrinsicSum Q x u z

theorem turn_exists (w : rw_marked Q e o f M D P) : ∃ i, Turn Q e o i := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,_,_,_,ii,_⟩ := an_quarter w en
  exact ⟨i,n,en,ii⟩

theorem turn_axis (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    Aligned Q e i := by
  obtain ⟨_,_,ii⟩ := hi
  exact ad_axis w ii

theorem gaussian_axis (w : rw_marked Q e o f M D P) (hz : Gaussian Q e o i z) :
    Aligned Q e z := by
  obtain ⟨x,y,u,hx,hy,iy,xu⟩ := hz
  exact an_sum_axis w (am_star_axis w (whole_real w hx))
    (am_closed w iy (am_star_axis w (whole_real w hy))) xu

theorem gaussian_move (w : rw_marked Q e o f M D P) (hx : Gaussian Q e o i x)
    (xy : SameRow Q x y) : Gaussian Q e o i y := by
  obtain ⟨a,b,c,ha,hb,ib,ac⟩ := hx
  exact ⟨a,b,c,ha,hb,ib,(ag_rows w am_refl am_refl xy).mp ac⟩

theorem gaussian_real (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : Whole Q e o x) : Gaussian Q e o i x :=
  ⟨x,o,o,hx,.inl (rc_null am_refl),am_zero_right w (turn_axis w hi),
   ((an_group w).reversible.toProbeSum.zero (ra_origin w) x).2⟩

theorem gaussian_turn (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    Gaussian Q e o i i :=
  ⟨o,e,i,.inl (rc_null am_refl),.inl (count_one w),am_one_right w (turn_axis w hi),
   ((an_group w).reversible.toProbeSum.zero (ra_origin w) i).1⟩

theorem gaussian_add (w : rw_marked Q e o f M D P) (hx : Gaussian Q e o i x)
    (hy : Gaussian Q e o i y) (xy : IntrinsicSum Q x y z) : Gaussian Q e o i z := by
  obtain ⟨a,b,u,ha,hb,ib,au⟩ := hx
  obtain ⟨c,d,v,hc,hd,id',cv⟩ := hy
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,ac⟩ := plus a c
  obtain ⟨q,bd⟩ := plus b d
  obtain ⟨r,iq,_⟩ := am_total w (ad_axis w ib) q
  exact ⟨p,q,r,whole_add w ha hc ac,whole_add w hb hd bd,iq,
    raq_medial w au cv ac (ag_distrib w bd ib id' iq) xy⟩

theorem gaussian_neg (w : rw_marked Q e o f M D P) (hx : Gaussian Q e o i x)
    (xy : IntrinsicSum Q x y o) : Gaussian Q e o i y := by
  obtain ⟨a,b,u,ha,hb,ib,au⟩ := hx
  have g := an_group w
  obtain ⟨p,ap,_⟩ := g.inverse a
  obtain ⟨q,bq,_⟩ := g.inverse b
  have ri := ad_axis w ib
  obtain ⟨v,iq,_⟩ := am_total w ri q
  have uv := ag_distrib w bq ib iq (am_zero_right w ri)
  obtain ⟨r,pv⟩ := g.reversible.toProbeSum.total p v
  have ry := an_unique w (raq_neg_add w ap uv au pv) xy
  exact ⟨p,q,v,whole_neg w ha ap,whole_neg w hb bq,iq,(ag_rows w am_refl am_refl ry).mp pv⟩

/-- Closure under sums and opposites already gives all signed multiples. -/
theorem whole_action (w : rw_marked Q e o f M D P) (S : X → Prop) (so : S o)
    (add : ∀ a b c, S a → S b → IntrinsicSum Q a b c → S c)
    (neg : ∀ a b, S a → IntrinsicSum Q a b o → S b)
    (sx : S x) (hy : Whole Q e o y) (xy : am_mul Q e o x y z) : S z := by
  have rx := ad_axis w xy
  have counts : ∀ a, rc_count Q e o a → ∀ b, am_mul Q e o x a b → S b := by
    intro a ha
    refine rc_induct ha (fun p => ∀ b, am_mul Q e o x p b → S b) ?_ ?_
    · intro u uo v xv
      have vo := (am_zero w xv).mpr (.inr uo)
      exact add o o v so so ((rc_add_zero w am_refl).mpr (am_rev vo))
    intro u v _ ih uv b xb
    obtain ⟨c,xc,_⟩ := am_total w rx u
    exact add c x b (ih c xc) sx (ag_distrib w uv xc (am_one_right w rx) xb)
  rcases hy with h|⟨a,ha,ay⟩
  · exact counts y h z xy
  obtain ⟨p,xp,_⟩ := am_total w rx a
  exact neg p z (counts a ha p xp) (ag_distrib w ay xp xy (am_zero_right w rx))

/-- Minimality among all additive subgroups containing 1 and i. -/
theorem gaussian_span (w : rw_marked Q e o f M D P) (hz : Gaussian Q e o i z)
    (S : X → Prop) (so : S o) (se : S e) (si : S i)
    (add : ∀ a b c, S a → S b → IntrinsicSum Q a b c → S c)
    (neg : ∀ a b, S a → IntrinsicSum Q a b o → S b) : S z := by
  obtain ⟨x,y,u,hx,hy,iy,xu⟩ := hz
  exact add x u z (whole_action w S so add neg se hx am_one_left)
    (whole_action w S so add neg si hy iy) xu

/-- Either choice of square root of minus one generates the same lattice. -/
theorem gaussian_change (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hj : Turn Q e o j)
    (hz : Gaussian Q e o i z) : Gaussian Q e o j z := by
  have h := gaussian_turn w hj
  have ji : Gaussian Q e o j i := by
    obtain ⟨n,en,ii⟩ := hi
    obtain ⟨m,em,jj⟩ := hj
    rcases rr_square_split w jj (am_move w ii am_refl am_refl (an_unique w en em)) with r|s
    · exact gaussian_move w h r
    exact gaussian_neg w h s
  exact gaussian_span w hz (Gaussian Q e o j)
    (gaussian_real w hj (.inl (rc_null am_refl))) (gaussian_real w hj (.inl (count_one w))) ji
    (fun _ _ _ => gaussian_add w) (fun _ _ => gaussian_neg w)

theorem gaussian_rotate (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : Gaussian Q e o i x) (ix : am_mul Q e o i x y) : Gaussian Q e o i y := by
  obtain ⟨n,en,ii⟩ := hi
  obtain ⟨a,b,u,ha,hb,ib,au⟩ := hx
  have ri := ad_axis w ii
  obtain ⟨v,ia,_⟩ := am_total w ri a
  obtain ⟨d,iu,_⟩ := am_total w ri u
  exact ⟨d,a,v,whole_neg w hb (an_twice w en ii ib iu),ha,ia,
    an_swap w (ag_distrib w au ia iu ix)⟩

theorem gaussian_mul (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : Gaussian Q e o i x) (hy : Gaussian Q e o i y)
    (xy : am_mul Q e o x y z) : Gaussian Q e o i z := by
  obtain ⟨a,b,u,ha,hb,ib,au⟩ := hy
  have rx := ad_axis w xy
  obtain ⟨v,xi,_⟩ := am_total w rx i
  obtain ⟨p,xa,_⟩ := am_total w rx a
  obtain ⟨q,xu,_⟩ := am_total w rx u
  have hv := gaussian_rotate w hi hx (ah_reverse w (turn_axis w hi) xi)
  have closed {c d t : X} (hc : Gaussian Q e o i c) (hd : Whole Q e o d)
      (m : am_mul Q e o c d t) : Gaussian Q e o i t :=
    whole_action w (Gaussian Q e o i) (gaussian_real w hi (.inl (rc_null am_refl)))
      (fun _ _ _ => gaussian_add w) (fun _ _ => gaussian_neg w) hc hd m
  exact gaussian_add w (closed hx ha xa) (closed hv hb (am_compose w xi ib xu))
    (ag_distrib w au xa xu xy)

#print axioms turn_exists
#print axioms turn_axis
#print axioms gaussian_axis
#print axioms gaussian_move
#print axioms gaussian_real
#print axioms gaussian_turn
#print axioms gaussian_add
#print axioms gaussian_neg
#print axioms whole_action
#print axioms gaussian_span
#print axioms gaussian_change
#print axioms gaussian_rotate
#print axioms gaussian_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
