import BIvSplit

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The positive prices cover the interval d | i | b in divisibility order.
    Here b = d*t, with t recording the prime steps already taken. -/
def BIvPay (Q : X → X → Prop) (e o : X) (F : X → X → Prop)
    (n k d b : X) (R : X → X → Prop) : Prop :=
  ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n → R i y →
    rc_count Q e o y ∧ (CountDvd Q e o d i → CountDvd Q e o i b →
      ∀ v x, BKAt Q e o F n i v → am_mul Q e o k v x → Box Q e o x y)

theorem biv_branch (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (miss : ¬ CountDvd Q e o p t)
    (nd : ¬ SameRow Q d o)
    (dp : am_mul Q e o d p r) (dt : am_mul Q e o d t a)
    (ab : CountDvd Q e o a b)
    (pay : BIvPay Q e o F n k d b R) :
    BIvPay Q e o F n k d a (BIvPart Q o (fun i => ¬ CountDvd Q e o r i) R) ∧
    BIvPay Q e o F n k r b (BIvPart Q o (CountDvd Q e o r) R) := by
  constructor
  · rintro i y hi ni lim (⟨_,iy⟩|⟨yes,yo⟩)
    · obtain ⟨hy,get⟩ := pay i y hi ni lim iy
      exact ⟨hy,fun di ia => get di (cd_trans w ia ab)⟩
    refine ⟨rc_null yo,?_⟩
    intro _ ia
    refine (yes ?_).elim
    intro ri
    obtain ⟨j,hj,rj⟩ := cd_trans w ri ia
    obtain ⟨q,_,pj⟩ := cd_mul w hp.1 hj
    have qt := (am_cancel w nd (bhc_assoc w dp pj rj) dt).mpr am_refl
    exact miss ⟨j,hj,am_move w pj am_refl am_refl qt⟩
  rintro i y hi ni lim (⟨_,iy⟩|⟨no,yo⟩)
  · obtain ⟨hy,get⟩ := pay i y hi ni lim iy
    exact ⟨hy,fun ri => get (cd_trans w ⟨p,hp.1,dp⟩ ri)⟩
  exact ⟨rc_null yo,fun ri => (no ri).elim⟩

/-- A spacing beyond the endpoint is silent at both interpolated indices. -/
theorem biv_past (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hn : rc_count Q e o n) (lt : Smaller Q e o n d)
    (read : BKAt Q e o F n d v) : SameRow Q v o := by
  have div : CountDivision Q e o d n o n :=
    ⟨rc_null am_refl,hn,lt,o,am_zero_right w (cd_axis w hd),
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) n).1⟩
  obtain ⟨i,q,_,_,_,_,_,_,_,_,hi,iq,actual,_,_,_,old,cur,_,_,_,sa,tb,ab⟩ :=
    bk_interpolate w data hd nd hn read
  have qo := (residue_unique w hd actual div).1
  have io := (iq.resolve_right (fun ie => roc_live w hi ie qo)).1
  have ao := (am_zero w sa).mpr (.inr (bk_empty w io old))
  have bo := (am_zero w tb).mpr (.inr (bk_empty w qo cur))
  exact am_trans (am_rev ((rc_add_zero w bo).mp ab)) ao

theorem biv_single (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hn : rc_count Q e o n) (db : SameRow Q d b)
    (pay : BIvPay Q e o F n k d b R) (scan : BOScan Q e o R o n s)
    (read : BKAt Q e o F n d v) (kv : am_mul Q e o k v x) : Box Q e o x s := by
  obtain ⟨hs,seen⟩ := biv_seen w scan (fun i y hi ni lim iy => (pay i y hi ni lim iy).1)
  rcases bds_bound w (.inl hd) hn with lt|dn
  · exact ⟨o,rc_null am_refl,⟨s,hs,((an_group w).reversible.toProbeSum.zero (ra_origin w) s).1⟩,
      .inl ((am_zero w kv).mpr (.inr (biv_past w data hd nd hn lt read)))⟩
  obtain ⟨i,y,hi,ni,di,iy,ys⟩ := seen d hd nd dn
  have lim := within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev di)⟩ dn
  have atN := bk_at_data w data hn
  obtain ⟨u,iu⟩ := atN.1 i hi ni
  have vu := atN.2.2 d i v u hd nd di read iu
  exact be_extent w ys ((pay i y hi ni lim iy).2 (cd_move w (cd_self w hd) am_refl di)
    (cd_move w (cd_self w hd) di db) u x iu (am_move w kv am_refl vu am_refl))

#print axioms BIvPay
#print axioms biv_branch
#print axioms biv_past
#print axioms biv_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
