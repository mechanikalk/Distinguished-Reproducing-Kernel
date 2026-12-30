import BYaReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f t m a p s x y j b k l v z : X}

/-- Compare the period and its surviving count with the second
    reading a by clearing both products at the same period. -/
def BYbRatio (Q : X → X → Prop) (e o t m a : X) : Prop :=
  ∀ u v x y, am_mul Q e o t t u → am_mul Q e o t u v →
    am_mul Q e o a a x → am_mul Q e o m x y → Within Q e o v y

/-- The repeated prime case is equal. For a fresh prime, xy + 1 = p²
    and p ≤ xy, so p(xy + 1) ≤ (p + 1)xy. -/
theorem byb_ratio_prime (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (ok : (SameRow Q x p ∧ SameRow Q y p) ∨
      (IntrinsicSum Q x e p ∧ IntrinsicSum Q p e y)) : BYbRatio Q e o p x y := by
  intro u v r z pp pu yy xr
  rcases ok with ⟨xp,yp⟩|⟨xe,pe⟩
  · have zv := am_congr w xr pu xp (am_congr w yy pp yp yp)
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev zv)⟩
  have grp := an_group w
  obtain ⟨i,_,xp⟩ := cd_mul w hx hp.1
  obtain ⟨d,hd,xy⟩ := cd_mul w hx hy
  obtain ⟨g,_,pd⟩ := cd_mul w hp.1 hd
  have ip := ad_right w grp xe xp am_one_left pp
  have ix := ag_distrib w pe xp (am_one_right w (cd_axis w hx)) xy
  have de := an_swap w (az_rotate w (an_swap w xe) (an_swap w ix) (an_swap w ip))
  have nx := fun xo => hp.2.2.1 (am_rev ((rc_add_zero w xo).mp (an_swap w xe)))
  have yd := be_mono w hy (be_pos w hx nx) (am_one_right w (cd_axis w hy))
    (aq_comm w xy (cd_axis w hy))
  exact bds_harmonic_add w (bo_inside w) (within_trans w ⟨e,count_one w,pe⟩ yd)
    (ag_distrib w de pd (am_one_right w (cd_axis w hp.1)) pu)
    (ad_right w grp pe pd am_one_left (packet_commute w xy yy xr))

/-- The two local factors act on the same old readings at every step. -/
theorem byb_ratio_step (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hm : rc_count Q e o m) (ha : rc_count Q e o a)
    (old : BYbRatio Q e o t m a) (hp : CountPrime Q e o p)
    (prod : am_mul Q e o p t s) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (ok : (SameRow Q x p ∧ SameRow Q y p) ∨
      (IntrinsicSum Q x e p ∧ IntrinsicSum Q p e y))
    (xm : am_mul Q e o x m j) (ya : am_mul Q e o y a b) : BYbRatio Q e o s j b := by
  intro u v r z ss su bb jr
  obtain ⟨c,hc,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨d,hd,tt⟩ := cd_mul w ht ht
  obtain ⟨g,hg,pc⟩ := cd_mul w hp.1 hc
  obtain ⟨h,_,td⟩ := cd_mul w ht hd
  obtain ⟨i,hi,yy⟩ := cd_mul w hy hy
  obtain ⟨l,hl,aa⟩ := cd_mul w ha ha
  obtain ⟨q,_,xi⟩ := cd_mul w hx hi
  obtain ⟨n,hn,ml⟩ := cd_mul w hm hl
  obtain ⟨k,_,gn⟩ := cd_mul w hg hn
  have gh := aq_quad w prod (aq_quad w prod prod pp tt ss) pc td su
  have qn := aq_quad w xm (aq_quad w ya ya yy aa bb) xi ml jr
  have gq := byb_ratio_prime w hp hx hy ok c g i q pp pc yy xi
  exact within_trans w (be_mono w hg (old d h l n tt td aa ml) gh gn)
    (be_mono w hn gq (aq_comm w gn (cd_axis w hn)) (aq_comm w qn (cd_axis w hn)))

/-- From k²m ≤ t and t³ ≤ ma² we have m(kt)² ≤ ma².
    Cancel m and compare the two count magnitudes. -/
theorem byb_ratio_bound (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (_nt : ¬ SameRow Q t o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (ratio : BYbRatio Q e o t m a) (hk : rc_count Q e o k)
    (kk : am_mul Q e o k k l) (lm : am_mul Q e o l m v)
    (vt : Within Q e o v t) (kt : am_mul Q e o k t z) : Within Q e o z a := by
  have hz := count_mul w hk ht kt
  obtain ⟨u,hu,tt⟩ := cd_mul w ht ht
  obtain ⟨c,_,tu⟩ := cd_mul w ht hu
  obtain ⟨x,hx,aa⟩ := cd_mul w ha ha
  obtain ⟨y,_,mx⟩ := cd_mul w hm hx
  obtain ⟨r,hr,zz⟩ := cd_mul w hz hz
  obtain ⟨s,_,mr⟩ := cd_mul w hm hr
  have vu := am_compose w (aq_comm w lm (cd_axis w hm)) (aq_quad w kt kt kk tt zz) mr
  have sc := be_mono w hu vt (aq_comm w vu (cd_axis w hu)) (aq_comm w tu (cd_axis w hu))
  exact bk_upper w (bb_square_root w (.inl hz) ha na zz aa
    (be_order w hm nm hr hx mr mx (within_trans w sc (ratio u c x y tt tu aa mx))))

#print axioms BYbRatio
#print axioms byb_ratio_prime
#print axioms byb_ratio_step
#print axioms byb_ratio_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
