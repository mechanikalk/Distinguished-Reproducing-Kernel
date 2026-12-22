import RRSplit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {K L W : X → X → X → Prop} {g l k' j' h' : X}

/-- The graph may use any nonempty selection of names for each value.
    Mass conservation imposes no prescribed multiplier on either axis. -/
def RRConserve (Q : X → X → Prop) (e o h : X) (W : X → X → X → Prop) : Prop :=
  (∀ k j, rc_count Q e o k → rc_count Q e o j → ∃ t, W k j t) ∧
  (∀ k j t, SameRow Q k o → SameRow Q j o → W k j t → SameRow Q t h) ∧
  (∀ k j i m t x y, rc_count Q e o k → rc_count Q e o j →
    IntrinsicSum Q k e i → IntrinsicSum Q j e m →
    W k j t → W i j x → W k m y → IntrinsicSum Q x y t)

/-- Only the first successor is prescribed, in the forward direction. -/
def RROneAxis (Q : X → X → Prop) (e o u h : X) (W : X → X → X → Prop) : Prop :=
  RRConserve Q e o h W ∧
  (∀ k j i t x, rc_count Q e o k → rc_count Q e o j →
    IntrinsicSum Q k e i → W k j t → W i j x → am_mul Q e o u t x)

/-- Supply all names of the observed rows, keeping the input names. -/
def RRRowHull (Q : X → X → Prop) (W : X → X → X → Prop) (k j t : X) : Prop :=
  ∃ s, W k j s ∧ SameRow Q s t

theorem rr_axis_second (w : rw_marked Q e o f M D P) (ru : Aligned Q e u)
    (uv : IntrinsicSum Q u v e) (S : RROneAxis Q e o u h W)
    (ck : rc_count Q e o k) (cj : rc_count Q e o j)
    (jm : IntrinsicSum Q j e m) (wt : W k j t) (wy : W k m y) :
    am_mul Q e o v t y := by
  obtain ⟨i,ki⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨x,wx⟩ := S.1.1 i j (rc_succ ck ki) cj
  obtain ⟨z,vz,_⟩ := am_total w (az_diff_axis w ru am_unit uv) t
  have xy := S.1.2.2 k j i m t x y ck cj ki jm wt wx wy
  have xt := S.2 k j i t x ck cj ki wt wx
  have xz := ad_right w (an_group w) uv xt vz am_one_left
  exact am_move w vz am_refl am_refl ((an_group w).cancel xz xy am_refl)

theorem rr_hull_product (w : rw_marked Q e o f M D P) (st : SameRow Q s t)
    (existsRow : ∃ x, W k j x) (mul : ∀ x, W k j x → am_mul Q e o u s x) :
    RRRowHull Q W k j y ↔ am_mul Q e o u t y := by
  constructor
  · rintro ⟨x,wx,xy⟩
    exact am_move w (mul x wx) am_refl st xy
  · intro ty
    obtain ⟨x,wx⟩ := existsRow
    exact ⟨x,wx,am_congr w (mul x wx) ty am_refl st⟩

/-- Total graphs with conservation and one forward law are exactly
    the graphs whose output rows satisfy both complete successor laws. -/
theorem rr_axis_iff (w : rw_marked Q e o f M D P) (ru : Aligned Q e u)
    (uv : IntrinsicSum Q u v e) :
    RROneAxis Q e o u h W ↔ RRSplit Q e o u v h (RRRowHull Q W) := by
  constructor
  · intro S
    constructor
    · intro k j t ko jo
      constructor
      · rintro ⟨s,ws,st⟩
        exact am_trans (am_rev st) (S.1.2.1 k j s ko jo ws)
      · intro th
        obtain ⟨s,ws⟩ := S.1.1 k j (rc_null ko) (rc_null jo)
        exact ⟨s,ws,am_trans (S.1.2.1 k j s ko jo ws) (am_rev th)⟩
    · rintro k j t ck cj ⟨s,ws,st⟩
      constructor
      · intro i x ki
        exact rr_hull_product w st (S.1.1 i j (rc_succ ck ki) cj)
          (fun y wy => S.2 k j i s y ck cj ki ws wy)
      · intro m y jm
        exact rr_hull_product w st (S.1.1 k m ck (rc_succ cj jm))
          (fun _ wy => rr_axis_second w ru uv S ck cj jm ws wy)
  · intro S
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro k j ck cj
      obtain ⟨_,⟨s,ws,_⟩,_⟩ := rr_split_total w ru (az_diff_axis w ru am_unit uv) S ck cj
      exact ⟨s,ws⟩
    · intro k j t ko jo wt
      exact (S.1 k j t ko jo).mp ⟨t,wt,am_refl⟩
    · intro k j i m t x y ck cj ki jm wt wx wy
      exact rr_split_add w uv S ck cj ki jm ⟨t,wt,am_refl⟩ ⟨x,wx,am_refl⟩ ⟨y,wy,am_refl⟩
    · intro k j i t x ck cj ki wt wx
      exact ((S.2 k j t ck cj ⟨t,wt,am_refl⟩).1 i x ki).mp ⟨x,wx,am_refl⟩

/-- To identify exact graphs in place of rows, closure under renaming
    outputs is both necessary and sufficient. -/
theorem rr_axis_full (w : rw_marked Q e o f M D P) (ru : Aligned Q e u)
    (uv : IntrinsicSum Q u v e) :
    RRSplit Q e o u v h W ↔ RROneAxis Q e o u h W ∧
      ∀ k j s t, rc_count Q e o k → rc_count Q e o j →
        W k j s → SameRow Q s t → W k j t := by
  have rv := az_diff_axis w ru am_unit uv
  constructor
  · intro S
    refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
    · intro k j ck cj
      obtain ⟨t,wt,_⟩ := rr_split_total w ru rv S ck cj
      exact ⟨t,wt⟩
    · intro k j t ko jo wt
      exact (S.1 k j t ko jo).mp wt
    · intro k j i m t x y ck cj ki jm wt wx wy
      exact rr_split_add w uv S ck cj ki jm wt wx wy
    · intro k j i t x ck cj ki wt wx
      exact ((S.2 k j t ck cj wt).1 i x ki).mp wx
    · intro k j s t ck cj ws st
      have eq := (rr_split_iff w ru rv).mp S
      obtain ⟨a,b,g,uk,vj,ab,gh⟩ := (eq k j s ck cj).mp ws
      exact (eq k j t ck cj).mpr ⟨a,b,g,uk,vj,ab,am_move w gh am_refl am_refl st⟩
  · rintro ⟨S,closed⟩
    have hull := (rr_axis_iff w ru uv).mp S
    apply (rr_split_iff w ru rv).mpr
    intro k j t ck cj
    apply Iff.trans _ ((rr_split_iff w ru rv).mp hull k j t ck cj)
    refine ⟨fun wt => ⟨t,wt,am_refl⟩,?_⟩
    rintro ⟨s,ws,st⟩
    exact closed k j s t ck cj ws st

/-- For children summing to t, the predecessor carries the first child
    to the second exactly when the first is the reciprocal action on t.
    No division by a child or parent is used. -/
theorem rr_axis_ratio (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (nu : am_mul Q e o n u e)
    (prev : IntrinsicSum Q p e n) (xy : IntrinsicSum Q x y t) :
    am_mul Q e o p x y ↔ am_mul Q e o u t x := by
  have g := an_group w
  have ru := am_star_axis w (ro_self w (cut_inverse w pn nu).1)
  obtain ⟨r,nx,_⟩ := am_total w (ad_axis w nu) x
  constructor
  · intro py
    have rt := g.single (ad_right w g prev py am_one_left nx) (an_swap w xy)
    obtain ⟨s,ut,_⟩ := am_total w ru t
    have nt := am_move w nx am_refl am_refl rt
    exact am_move w ut am_refl am_refl (am_rev (am_assoc w (aq_comm w nu ru) nt am_one_left ut))
  · intro ux
    have tr := am_assoc w nu ux am_one_left nx
    have rp := az_diff_axis w am_unit (ad_axis w nu) (an_swap w prev)
    obtain ⟨z,pz,_⟩ := am_total w rp x
    have xz := an_swap w (ad_right w g prev pz am_one_left nx)
    exact am_move w pz am_refl am_refl (g.cancel xz xy (am_rev tr))

/-- The predecessor comparison may replace the first-axis multiplier
    everywhere, including at the input one and at vanishing parents. -/
theorem rr_axis_relative (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (nu : am_mul Q e o n u e)
    (prev : IntrinsicSum Q p e n) :
    RROneAxis Q e o u h W ↔ RRConserve Q e o h W ∧
      ∀ k j i m t x y, rc_count Q e o k → rc_count Q e o j →
        IntrinsicSum Q k e i → IntrinsicSum Q j e m →
        W k j t → W i j x → W k m y → am_mul Q e o p x y := by
  constructor
  · intro S
    refine ⟨S.1,?_⟩
    intro k j i m t x y ck cj ki jm wt wx wy
    have xy := S.1.2.2 k j i m t x y ck cj ki jm wt wx wy
    exact (rr_axis_ratio w pn nu prev xy).mpr (S.2 k j i t x ck cj ki wt wx)
  · rintro ⟨mass,ratio⟩
    refine ⟨mass,?_⟩
    intro k j i t x ck cj ki wt wx
    obtain ⟨m,jm⟩ := (an_group w).reversible.toProbeSum.total j e
    obtain ⟨y,wy⟩ := mass.1 k m ck (rc_succ cj jm)
    have xy := mass.2.2 k j i m t x y ck cj ki jm wt wx wy
    exact (rr_axis_ratio w pn nu prev xy).mp (ratio k j i m t x y ck cj ki jm wt wx wy)

/-- A single positive count and a single initial reciprocal square
    support two distinct positive splits, interchanged by swapping the
    multipliers. Both graphs satisfy conservation. -/
def RRAxisWitness (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ x n u v h p q W L, IntrinsicSum Q e e x ∧ IntrinsicSum Q x e n ∧
    rc_count Q e o n ∧ ro_positive Q e o n ∧ am_mul Q e o n u e ∧
    IntrinsicSum Q u v e ∧ ro_positive Q e o u ∧ ro_positive Q e o v ∧
    ¬ SameRow Q u v ∧ am_mul Q e o u u h ∧
    RROneAxis Q e o u h W ∧ RROneAxis Q e o v h L ∧
    W o o h ∧ L o o h ∧ W e o p ∧ L e o q ∧ ¬ SameRow Q p q

theorem rr_axis_witness (w : rw_marked Q e o f M D P) : RRAxisWitness Q e o := by
  have group := an_group w
  obtain ⟨x,two⟩ := group.reversible.toProbeSum.total e e
  obtain ⟨n,three⟩ := group.reversible.toProbeSum.total x e
  have px := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pn := ro_rise w px.1 (ro_unit w) three
  obtain ⟨u,ru,_,_,nu,_⟩ := am_inverse w (am_star_axis w (ro_self w pn.1)) pn.2
  obtain ⟨v,xu,_⟩ := am_total w (am_star_axis w (ro_self w px.1)) u
  have vu := ad_right w group three xu am_one_left nu
  have uv := an_swap w vu
  have pu := cut_inverse w pn nu
  have pv := ro_times w px pu xu
  have rv := am_closed w xu ru
  have diff : ¬ SameRow Q u v := by
    intro same
    have xe := (am_cancel w pu.2 (aq_comm w xu ru) (am_one_right w ru)).mpr (am_rev same)
    exact am_one_live w (group.cancel two (group.reversible.toProbeSum.zero (ra_origin w) e).2 xe)
  obtain ⟨h,uu,_⟩ := am_total w ru u
  obtain ⟨p,uh,_⟩ := am_total w ru h
  obtain ⟨q,vh,_⟩ := am_total w rv h
  have left := rr_power_split (h:=h) w ru rv
  have right := rr_power_split (h:=h) w rv ru
  have wh := (left.1 o o h am_refl am_refl).mpr am_refl
  have lh := (right.1 o o h am_refl am_refl).mpr am_refl
  have co : rc_count Q e o o := rc_null am_refl
  have oe := (group.reversible.toProbeSum.zero (ra_origin w) e).1
  have wp := ((left.2 o o h co co wh).1 e p oe).mpr uh
  have lq := ((right.2 o o h co co lh).1 e q oe).mpr vh
  refine ⟨x,n,u,v,h,p,q,RRSplitPower Q e o u v h,RRSplitPower Q e o v u h,
    two,three,rc_succ (rc_succ (count_one w) two) three,pn,nu,uv,pu,pv,diff,uu,
    ((rr_axis_full w ru uv).mp left).1,((rr_axis_full w rv vu).mp right).1,
    wh,lh,wp,lq,?_⟩
  intro pq
  have rh := am_closed w uu ru
  exact diff ((am_cancel w (aq_live w uu pu.2 pu.2) (aq_comm w uh rh) (aq_comm w vh rh)).mpr pq)

def RRAxisLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ u v h W, Aligned Q e u → IntrinsicSum Q u v e →
    (RROneAxis Q e o u h W ↔ RRSplit Q e o u v h (RRRowHull Q W)) ∧
    (RRSplit Q e o u v h W ↔ RROneAxis Q e o u h W ∧
      ∀ k j s t, rc_count Q e o k → rc_count Q e o j →
        W k j s → SameRow Q s t → W k j t) ∧
    (RROneAxis Q e o u h W → ∀ k j m t y, rc_count Q e o k → rc_count Q e o j →
      IntrinsicSum Q j e m → W k j t → W k m y → am_mul Q e o v t y)) ∧
  (∀ n u p h W, ro_positive Q e o n → am_mul Q e o n u e → IntrinsicSum Q p e n →
    (RROneAxis Q e o u h W ↔ RRConserve Q e o h W ∧
      ∀ k j i m t x y, rc_count Q e o k → rc_count Q e o j →
        IntrinsicSum Q k e i → IntrinsicSum Q j e m →
        W k j t → W i j x → W k m y → am_mul Q e o p x y)) ∧
  RRAxisWitness Q e o

theorem rr_axis_laws (w : rw_marked Q e o f M D P) : RRAxisLaws Q e o := by
  refine ⟨?_,fun _ _ _ _ _ pn nu prev => rr_axis_relative w pn nu prev,rr_axis_witness w⟩
  intro u v h W ru uv
  exact ⟨rr_axis_iff w ru uv,rr_axis_full w ru uv,
    fun S _ _ _ _ _ ck cj jm wt wy => rr_axis_second w ru uv S ck cj jm wt wy⟩

#print axioms RRConserve
#print axioms RROneAxis
#print axioms RRRowHull
#print axioms rr_axis_second
#print axioms rr_hull_product
#print axioms rr_axis_iff
#print axioms rr_axis_full
#print axioms rr_axis_ratio
#print axioms rr_axis_relative
#print axioms RRAxisWitness
#print axioms rr_axis_witness
#print axioms RRAxisLaws
#print axioms rr_axis_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
