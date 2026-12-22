import DivisorReadings

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d h k x : X}

/-- The counts strictly above the unit and at most h. -/
def CountBand (Q : X → X → Prop) (e o h x : X) : Prop :=
  rc_count Q e o x ∧ Smaller Q e o e x ∧ Within Q e o x h

/-- A symmetric pairing on the given domain must pair some row with itself.
    Two names for the same input row must give the same output row. -/
def OddFixed (Q : X → X → Prop) (S : X → Prop) : Prop :=
  ∀ R : X → X → Prop, (∀ x, S x → ∃ y, S y ∧ R x y) →
    (∀ x y, S x → S y → R x y → R y x) →
    (∀ x x' y y', S x → S x' → S y → S y' → SameRow Q x x' →
      R x y → R x' y' → SameRow Q y y') →
    ∃ x y, S x ∧ S y ∧ R x y ∧ SameRow Q x y

/-- Adjoin two distinct new rows a and b. Pair their former partners u and v
    on the old domain if both are there. If a and b were paired with each
    other, the old relation already covers the old domain. -/
theorem odd_reconnect (w : rw_marked Q e o f M D P) {S T : X → Prop}
    (old : OddFixed Q S) (ha : T a) (hb : T b) (nab : ¬ SameRow Q a b)
    (sub : ∀ x, S x → T x)
    (sep : ∀ x, S x → (¬ SameRow Q x a) ∧ (¬ SameRow Q x b))
    (split : ∀ x, T x → S x ∨ SameRow Q x a ∨ SameRow Q x b) :
    OddFixed Q T := by
  intro R total sym single
  obtain ⟨u,hu,au⟩ := total a ha
  obtain ⟨v,hv,bv⟩ := total b hb
  have ua := sym a u ha hu au
  have vb := sym b v hb hv bv
  rcases hs_row_cases w u a with same|nua
  · exact ⟨u,a,hu,ha,ua,same⟩
  rcases hs_row_cases w v b with same|nvb
  · exact ⟨v,b,hv,hb,vb,same⟩
  have nuv : ¬ SameRow Q u v := fun uv => nab (single u v a b hu hv ha hb uv ua vb)
  let L (x y : X) := R x y ∨ (SameRow Q x u ∧ SameRow Q y v) ∨
    (SameRow Q x v ∧ SameRow Q y u)
  have cover : ∀ x, S x → ∃ y, S y ∧ L x y := by
    intro x hx
    obtain ⟨y,hy,xy⟩ := total x (sub x hx)
    have yx := sym x y (sub x hx) hy xy
    rcases split y hy with sy|ya|yb
    · exact ⟨y,sy,.inl xy⟩
    · have xu := single y a x u hy ha (sub x hx) hu ya yx au
      rcases split v hv with sv|va|same
      · exact ⟨v,sv,.inr (.inl ⟨xu,am_refl⟩)⟩
      · have xb := single y v x b hy hv (sub x hx) hb (am_trans ya (am_rev va)) yx vb
        exact ((sep x hx).2 xb).elim
      exact (nvb same).elim
    have xv := single y b x v hy hb (sub x hx) hv yb yx bv
    rcases split u hu with su|same|ub
    · exact ⟨u,su,.inr (.inr ⟨xv,am_refl⟩)⟩
    · exact (nua same).elim
    have xa := single y u x a hy hu (sub x hx) ha (am_trans yb (am_rev ub)) yx ua
    exact ((sep x hx).1 xa).elim
  have back : ∀ x y, S x → S y → L x y → L y x := by
    rintro x y hx hy (xy|⟨xu,yv⟩|⟨xv,yu⟩)
    · exact .inl (sym x y (sub x hx) (sub y hy) xy)
    · exact .inr (.inr ⟨yv,xu⟩)
    exact .inr (.inl ⟨yu,xv⟩)
  have direct : ∀ x y, S x → S y → R x y → (¬ SameRow Q x u) ∧ (¬ SameRow Q x v) := by
    intro x y hx hy xy
    exact ⟨fun xu => (sep y hy).1 (single x u y a (sub x hx) hu (sub y hy) ha xu xy ua),
      fun xv => (sep y hy).2 (single x v y b (sub x hx) hv (sub y hy) hb xv xy vb)⟩
  have unique : ∀ x z y t, S x → S z → S y → S t → SameRow Q x z →
      L x y → L z t → SameRow Q y t := by
    intro x z y t hx hz hy ht xz left right
    rcases left with xy|⟨xu,yv⟩|⟨xv,yu⟩
    · rcases right with zt|⟨zu,_⟩|⟨zv,_⟩
      · exact single x z y t (sub x hx) (sub z hz) (sub y hy) (sub t ht) xz xy zt
      · exact ((direct x y hx hy xy).1 (am_trans xz zu)).elim
      exact ((direct x y hx hy xy).2 (am_trans xz zv)).elim
    · rcases right with zt|⟨_,tv⟩|⟨zv,_⟩
      · exact ((direct z t hz ht zt).1 (am_trans (am_rev xz) xu)).elim
      · exact am_trans yv (am_rev tv)
      exact (nuv (am_trans (am_rev xu) (am_trans xz zv))).elim
    rcases right with zt|⟨zu,_⟩|⟨_,tu⟩
    · exact ((direct z t hz ht zt).2 (am_trans (am_rev xz) xv)).elim
    · exact (nuv (am_trans (am_rev zu) (am_trans (am_rev xz) xv))).elim
    exact am_trans yu (am_rev tu)
  obtain ⟨x,y,hx,hy,link,same⟩ := old L cover back unique
  rcases link with xy|⟨xu,yv⟩|⟨xv,yu⟩
  · exact ⟨x,y,sub x hx,sub y hy,xy,same⟩
  · exact (nuv (am_trans (am_rev xu) (am_trans same yv))).elim
  exact (nuv (am_trans (am_rev yu) (am_trans (am_rev same) xv))).elim

theorem odd_no_back (w : rw_marked Q e o f M D P)
    (ab : Smaller Q e o a b) (ba : Within Q e o b a) : False := by
  obtain ⟨u,hu,nu,au⟩ := ab
  obtain ⟨v,hv,bv⟩ := ba
  have g := an_group w
  obtain ⟨z,uv⟩ := g.reversible.toProbeSum.total u v
  have zo := g.cancel (az_rotate w au uv bv) (g.reversible.toProbeSum.zero (ra_origin w) a).2 am_refl
  exact nu (ro_proper w (roc_nonnegative w hu) (roc_nonnegative w hv)
    ((ag_rows w am_refl am_refl zo).mp uv)).1

/-- Reducing an upper bound by one removes just its last row. -/
theorem odd_upper (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a e b) (xb : Within Q e o x b) :
    Within Q e o x a ∨ SameRow Q x b := by
  obtain ⟨v,hv,xv⟩ := xb
  rcases rc_cases hv with vo|⟨c,hc,cv⟩
  · exact .inr ((rc_add_zero w vo).mp xv)
  obtain ⟨t,xc⟩ := (an_group w).reversible.toProbeSum.total x c
  have ta := rc_injective w ((rc_add_step w cv xc).mp xv) ab am_refl
  exact .inl ⟨c,hc,(ag_rows w am_refl am_refl ta).mp xc⟩

theorem odd_pair_step (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (da : IntrinsicSum Q d e a) (ab : IntrinsicSum Q a e b)
    (old : OddFixed Q (CountBand Q e o d)) : OddFixed Q (CountBand Q e o b) := by
  have ha := rc_succ hd da
  have hb := rc_succ ha ab
  have one := count_one w
  have ab' : Within Q e o a b := ⟨e,one,ab⟩
  have db := within_trans w (show Within Q e o d a from ⟨e,one,da⟩) ab'
  have step : Smaller Q e o d a := ⟨e,one,am_one_live w,da⟩
  have ina : CountBand Q e o b a := ⟨ha,⟨d,hd,nd,an_swap w da⟩,ab'⟩
  have inb : CountBand Q e o b b := ⟨hb,⟨a,ha,roc_live w hd da,an_swap w ab⟩,
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩⟩
  have nab : ¬ SameRow Q a b := fun same => odd_no_back w
    (show Smaller Q e o a b from ⟨e,one,am_one_live w,ab⟩)
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev same)⟩
  refine odd_reconnect w old ina inb nab ?_ ?_ ?_
  · intro x hx
    exact ⟨hx.1,hx.2.1,within_trans w hx.2.2 db⟩
  · rintro x ⟨_,_,v,hv,xv⟩
    refine ⟨fun xa => odd_no_back w step ⟨v,hv,(ag_rows w xa am_refl am_refl).mp xv⟩,?_⟩
    intro xb
    exact odd_no_back w step (within_trans w ab' ⟨v,hv,(ag_rows w xb am_refl am_refl).mp xv⟩)
  intro x hx
  rcases odd_upper w ab hx.2.2 with xa|xb
  · rcases odd_upper w da xa with xd|same
    · exact .inl ⟨hx.1,hx.2.1,xd⟩
    exact .inr (.inl same)
  exact .inr (.inr xb)

/-- A doubled nonzero bound leaves an odd number of rows above the unit.
    Every symmetric single-valued pairing covering this interval has a fixed row. -/
theorem count_odd_fixed (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k)
    (nk : ¬ SameRow Q k o) (kk : IntrinsicSum Q k k h) (R : X → X → Prop)
    (total : ∀ x, CountBand Q e o h x → ∃ y, CountBand Q e o h y ∧ R x y)
    (sym : ∀ x y, CountBand Q e o h x → CountBand Q e o h y → R x y → R y x)
    (single : ∀ x x' y y', CountBand Q e o h x → CountBand Q e o h x' →
      CountBand Q e o h y → CountBand Q e o h y' → SameRow Q x x' →
      R x y → R x' y' → SameRow Q y y') :
    ∃ x y, CountBand Q e o h x ∧ CountBand Q e o h y ∧ R x y ∧ SameRow Q x y := by
  have all : ∀ t, (¬ SameRow Q k o) → IntrinsicSum Q k k t →
      OddFixed Q (CountBand Q e o t) := by
    refine rc_induct hk (fun r => ∀ t, (¬ SameRow Q r o) → IntrinsicSum Q r r t →
      OddFixed Q (CountBand Q e o t)) ?_ ?_
    · intro r ro t nr
      exact (nr ro).elim
    intro a b ha ih ab t _ bb
    rcases hs_row_cases w a o with ao|na
    · have be := am_rev ((rc_add_zero w ao).mp (an_swap w ab))
      have two := (ag_rows w be be am_refl).mp bb
      have one := count_one w
      have top : CountBand Q e o t t := ⟨rc_succ one two,⟨e,one,am_one_live w,two⟩,
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩⟩
      intro A cover _ _
      obtain ⟨y,hy,ty⟩ := cover t top
      rcases odd_upper w two hy.2.2 with ye|yt
      · exact (odd_no_back w hy.2.1 ye).elim
      exact ⟨t,y,top,hy,ty,am_rev yt⟩
    have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨d,aa⟩ := plus a a
    obtain ⟨u,du⟩ := plus d e
    have ut := (rc_add_step w ab (an_swap w (az_rotate w aa ab du))).mp bb
    have nd : ¬ SameRow Q d o := fun zero =>
      na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w ha)
        ((ag_rows w am_refl am_refl zero).mp aa)).1
    exact odd_pair_step w (count_add w ha ha aa) nd du ut (ih d na aa)
  exact all h nk kk R total sym single

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Once a positive endpoint has been visited, the divisor scan has
    counted at least the unit and both readings are live. -/
theorem divisor_prefix_live (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (read : CountRead Q e o (fun x => CountDvd Q e o x p) n c s) (nn : ¬ SameRow Q n o) :
    (¬ SameRow Q c o) ∧ ¬ SameRow Q s o := by
  refine (read (fun x j u => rc_count Q e o j ∧ rc_count Q e o u ∧
    ((¬ SameRow Q x o) → (¬ SameRow Q j o) ∧ ¬ SameRow Q u o)) ?_ ?_).2.2 nn
  · exact fun _ _ _ ao jo uo => ⟨rc_null jo,rc_null uo,fun h => (h ao).elim⟩
  rintro a b j u k v ha ⟨hj,hu,ih⟩ ab (⟨_,jk,ub⟩|⟨miss,jk,uv⟩)
  · exact ⟨rc_succ hj jk,count_add w hu (rc_succ ha ab) ub,fun nb =>
      ⟨roc_live w hj jk,fun vo => nb (ro_proper w (roc_nonnegative w hu)
        (roc_nonnegative w (rc_succ ha ab)) ((ag_rows w am_refl am_refl vo).mp ub)).2⟩⟩
  have na : ¬ SameRow Q a o := by
    intro ao
    have eb := (rc_add_zero w ao).mp (an_swap w ab)
    exact miss ⟨p,hp,am_move w am_one_left eb am_refl am_refl⟩
  exact ⟨count_move w hj jk,count_move w hu uv,fun _ =>
    ⟨fun ko => (ih na).1 (am_trans jk ko),fun vo => (ih na).2 (am_trans uv vo)⟩⟩

end

#print axioms CountBand
#print axioms OddFixed
#print axioms odd_reconnect
#print axioms odd_no_back
#print axioms odd_upper
#print axioms odd_pair_step
#print axioms count_odd_fixed
#print axioms divisor_prefix_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
