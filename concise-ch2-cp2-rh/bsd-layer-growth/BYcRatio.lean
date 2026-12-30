import BYcRatioPrime

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m p q r s t u v x y φ : X}

/-- The same prime acts on both estimates and the period. Multiply
    the two inequalities before comparing the resulting readings. -/
theorem byc_ratio_step (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (ha : rc_count Q e o a)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (old : BYcRatio Q e o t a x y) (hp : CountPrime Q e o p)
    (prod : am_mul Q e o p t s) (hq : rc_count Q e o q) (hd : rc_count Q e o d)
    (ok : (SameRow Q q p ∧ SameRow Q d p ∧ SameRow Q r p) ∨
      (IntrinsicSum Q p e q ∧ IntrinsicSum Q d i p ∧ IntrinsicSum Q q i r ∧
        rc_count Q e o i ∧ ∃ j k l, IntrinsicSum Q i e j ∧ am_mul Q e o i j k ∧
          IntrinsicSum Q k k l ∧ Within Q e o l p))
    (qa : am_mul Q e o q a b) (up : am_mul Q e o r x u) (dy : am_mul Q e o d y v) :
    BYcRatio Q e o s b u v := by
  have hr : rc_count Q e o r := by
    rcases ok with ⟨_,_,rp⟩|⟨_,_,qi,hi,_⟩
    · exact count_move w hp.1 (am_rev rp)
    exact count_add w hq hi qi
  intro A B C U V ss sA bB uv UU
  obtain ⟨g,hg,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨h,hh,pg⟩ := cd_mul w hp.1 hg
  obtain ⟨z,hz,qh⟩ := cd_mul w hq hh
  obtain ⟨j,hj,rd⟩ := cd_mul w hr hd
  obtain ⟨k,_,jj⟩ := cd_mul w hj hj
  obtain ⟨l,hl,tt⟩ := cd_mul w ht ht
  obtain ⟨m,hm,tl⟩ := cd_mul w ht hl
  obtain ⟨n,_,am⟩ := cd_mul w ha hm
  obtain ⟨c,hc,xy⟩ := cd_mul w hx hy
  obtain ⟨w₀,hw,cc⟩ := cd_mul w hc hc
  obtain ⟨w₁,_,zw⟩ := cd_mul w hz hw
  have local' := byc_ratio_prime w hp hq hd ok g h z j k pp pg qh rd jj
  have zn := aq_quad w qa (aq_quad w prod (aq_quad w prod prod pp tt ss) pg tl sA) qh am bB
  have jc := aq_quad w up dy rd xy uv
  have kw := aq_quad w jc jc jj cc UU
  exact within_trans w (be_mono w hz (old l m n c w₀ tt tl am xy cc) zn zw)
    (be_mono w hw local' (aq_comm w zw (cd_axis w hw)) (aq_comm w kw (cd_axis w hw)))

/-- The first comparison gives k²t ≤ a. The second then bounds
    (kt²)² by (xy)², using the same a in both comparisons. -/
theorem byc_ratio_bound (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hφ : rc_count Q e o φ) (nφ : ¬ SameRow Q φ o)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o)
    (ratio0 : BYbRatio Q e o t φ a) (ratio : BYcRatio Q e o t a x y)
    (hk : rc_count Q e o k) (kk : am_mul Q e o k k l)
    (ll : am_mul Q e o l l j) (lm : am_mul Q e o j φ m)
    (mt : Within Q e o m t) (tt : am_mul Q e o t t b)
    (kt : am_mul Q e o k b u) (xy : am_mul Q e o x y v) :
    Within Q e o u v := by
  have hl := count_mul w hk hk kk
  have hb := count_mul w ht ht tt
  have hu := count_mul w hk hb kt
  have hv := count_mul w hx hy xy
  obtain ⟨z,_,lt⟩ := cd_mul w hl ht
  have za := byb_ratio_bound w ht nt hφ nφ ha na ratio0 hl ll lm mt lt
  obtain ⟨c,hc,tb⟩ := cd_mul w ht hb
  obtain ⟨d,_,ac⟩ := cd_mul w ha hc
  obtain ⟨r,_,bb⟩ := cd_mul w hb hb
  obtain ⟨s,_,uu⟩ := cd_mul w hu hu
  obtain ⟨q,_,vv⟩ := cd_mul w hv hv
  have zc := am_compose w lt (bhc_assoc w tt tb bb) (aq_quad w kt kt kk bb uu)
  have sd := be_mono w hc za (aq_comm w zc (cd_axis w hc)) (aq_comm w ac (cd_axis w hc))
  exact bk_upper w (bb_square_root w (.inl hu) hv (aq_live w xy nx ny) uu vv
    (within_trans w sd (ratio b c d v q tt tb ac xy vv)))

#print axioms byc_ratio_step
#print axioms byc_ratio_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
