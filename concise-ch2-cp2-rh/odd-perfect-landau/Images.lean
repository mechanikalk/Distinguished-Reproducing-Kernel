import Basis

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
variable {e o f a b i q x y z : X}

/-- Strong induction on counts. If a smaller count has the predecessor's
    row, use the induction hypothesis on every row below it. The predicate
    itself need not be invariant under renaming. -/
theorem row_count_descent (w : rw_marked Q e o f M D P)
    (S : X → Prop) (step : ∀ x, rc_count Q e o x →
      (∀ y, rc_count Q e o y → Smaller Q e o y x → S y) → S x)
    (hx : rc_count Q e o x) : S x := by
  apply step x hx
  refine rc_induct hx (fun n => ∀ y, rc_count Q e o y → Smaller Q e o y n → S y) ?_ ?_
  · rintro n no y hy ⟨v,hv,nv,yv⟩
    have sum := (ag_rows w am_refl am_refl no).mp yv
    exact (nv (ro_proper w (roc_nonnegative w hy) (roc_nonnegative w hv) sum).2).elim
  rintro a b _ ih ab y hy ⟨v,hv,nv,yv⟩
  obtain ⟨c,hc,cv⟩ := (rc_cases hv).resolve_left nv
  obtain ⟨t,yc⟩ := (an_group w).reversible.toProbeSum.total y c
  have ta := rc_injective w ((rc_add_step w cv yc).mp yv) ab am_refl
  have ya := (ag_rows w am_refl am_refl ta).mp yc
  rcases rc_cases hc with co|⟨d,hd,dc⟩
  · have same : SameRow Q y a := (rc_add_zero w co).mp ya
    apply step y hy
    rintro z hz ⟨u,hu,nu,zu⟩
    exact ih z hz ⟨u,hu,nu,(ag_rows w am_refl am_refl same).mp zu⟩
  refine ih y hy ⟨c,hc,?_,ya⟩
  intro co
  have sum := (ag_rows w am_refl am_refl co).mp dc
  exact am_one_live w (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w (count_one w)) sum).2

/-- The recursive call replaces the second input by a strictly smaller
    remainder. Induction takes place on recovered counts. -/
theorem row_euclidean_generator (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (ha : Gaussian Q e o i a) (hb : Gaussian Q e o i b) :
    ∃ d, CommonGenerator Q e o i a b d := by
  let Goal (n : X) := ∀ x y, Gaussian Q e o i x → Gaussian Q e o i y →
    NormAt Q e o y n → ∃ d, CommonGenerator Q e o i x y d
  have step : ∀ n, rc_count Q e o n →
      (∀ m, rc_count Q e o m → Smaller Q e o m n → Goal m) → Goal n := by
    intro n hn ih x y hx hy yn
    rcases hs_row_cases w y o with yo|ny
    · have ho := gaussian_real w hi (.inl (rc_null am_refl))
      exact ⟨x,hx,divides_self w hi hx,
        ⟨o,ho,am_move w (am_zero_right w (gaussian_axis w hx)) am_refl am_refl (am_rev yo)⟩,
        fun _ _ sx _ => sx⟩
    obtain ⟨q,p,r,m,hq,yq,pr,hr,rm,hm,lt⟩ := gaussian_division w hi hx hy ny yn hn
    obtain ⟨d,hd,dy,dr,gen⟩ := ih m hm lt y r hy hr rm
    have lin := multiples_linear w hi d
    have dp := lin.2 hq dy (aq_comm w yq (gaussian_axis w hq))
    exact ⟨d,hd,lin.1 dp dr pr,dy,
      fun S closed sx sy => gen S closed sy (linear_remainder w closed sx sy hq yq pr)⟩
  obtain ⟨n,bn,hn⟩ := gaussian_norm w hi hb
  exact row_count_descent w Goal step hn a b ha hb bn

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Only counting quotients are admitted. Arithmetic uses comparison rows. -/
def CountDvd (Q : X → X → Prop) (e o d n : X) : Prop :=
  ∃ k, rc_count Q e o k ∧ am_mul Q e o d k n

def CountPrime (Q : X → X → Prop) (e o p : X) : Prop :=
  rc_count Q e o p ∧ (¬ SameRow Q p o) ∧ (¬ SameRow Q p e) ∧
  ∀ x y, rc_count Q e o x → rc_count Q e o y → am_mul Q e o x y p →
    SameRow Q x e ∨ SameRow Q y e

theorem cd_axis (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x) :
    Aligned Q e x := am_star_axis w (rc_self w hx)

theorem cd_mul (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) : ∃ z, rc_count Q e o z ∧ am_mul Q e o x y z := by
  obtain ⟨z,xy,_⟩ := am_total w (cd_axis w hx) y
  exact ⟨z,count_mul w hx hy xy,xy⟩

theorem cd_zero (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (xo : SameRow Q x o) : CountDvd Q e o d x :=
  ⟨o,rc_null am_refl,am_move w (am_zero_right w (cd_axis w hd)) am_refl am_refl (am_rev xo)⟩

theorem cd_self (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x) :
    CountDvd Q e o x x := ⟨e,count_one w,am_one_right w (cd_axis w hx)⟩

theorem cd_move (w : rw_marked Q e o f M D P) (dvd : CountDvd Q e o x y)
    (xa : SameRow Q x a) (yb : SameRow Q y b) : CountDvd Q e o a b := by
  obtain ⟨k,hk,xk⟩ := dvd
  exact ⟨k,hk,am_move w xk xa am_refl yb⟩

theorem cd_trans (w : rw_marked Q e o f M D P)
    (ab : CountDvd Q e o a b) (bc : CountDvd Q e o b c) : CountDvd Q e o a c := by
  obtain ⟨x,hx,ax⟩ := ab
  obtain ⟨y,hy,by'⟩ := bc
  obtain ⟨z,hz,xy⟩ := cd_mul w hx hy
  obtain ⟨t,az,_⟩ := am_total w (ad_axis w ax) z
  exact ⟨z,hz,am_move w az am_refl am_refl (am_rev (am_assoc w ax xy by' az))⟩

theorem cd_add (w : rw_marked Q e o f M D P) (dx : CountDvd Q e o d x)
    (dy : CountDvd Q e o d y) (xy : IntrinsicSum Q x y z) : CountDvd Q e o d z := by
  obtain ⟨a,ha,da⟩ := dx
  obtain ⟨b,hb,db⟩ := dy
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  obtain ⟨t,dc,_⟩ := am_total w (ad_axis w da) c
  exact ⟨c,count_add w ha hb ab,
    am_move w dc am_refl am_refl ((an_group w).single (ag_distrib w ab da db dc) xy)⟩

/-- Subtract only a known summand. In the reverse quotient order the
    missing summand and the excess multiple must both be zero. -/
theorem cd_diff (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (hy : rc_count Q e o y) (dx : CountDvd Q e o d x)
    (dz : CountDvd Q e o d z) (xy : IntrinsicSum Q x y z) : CountDvd Q e o d y := by
  obtain ⟨a,ha,da⟩ := dx
  obtain ⟨b,hb,db⟩ := dz
  have group := an_group w
  rcases rc_distance w ha hb with ⟨c,hc,ac|bc⟩
  · obtain ⟨t,_,dc⟩ := cd_mul w hd hc
    exact ⟨c,hc,am_move w dc am_refl am_refl (group.cancel (ag_distrib w ac da dc db) xy am_refl)⟩
  obtain ⟨t,ht,dc⟩ := cd_mul w hd hc
  obtain ⟨u,yu⟩ := group.reversible.toProbeSum.total y t
  have uo := group.cancel (az_rotate w xy yu (ag_distrib w bc db dc da))
    (group.reversible.toProbeSum.zero (ra_origin w) x).2 am_refl
  exact cd_zero w hd (ro_proper w (roc_nonnegative w hy) (roc_nonnegative w ht)
    ((ag_rows w am_refl am_refl uo).mp yu)).1

/-- Every nontrivial cofactor forces a strict drop on removing it. -/
theorem cd_drop (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) (nz : ¬ SameRow Q z o) (xy : am_mul Q e o x y z)
    (ue : ¬ SameRow Q y e) : Smaller Q e o x z := by
  have nx := fun r => nz ((am_zero w xy).mpr (.inl r))
  have ny := fun r => nz ((am_zero w xy).mpr (.inr r))
  obtain ⟨a,ha,ay⟩ := (rc_cases hy).resolve_left ny
  have na : ¬ SameRow Q a o := fun ao => ue (am_rev ((rc_add_zero w ao).mp (an_swap w ay)))
  obtain ⟨t,ht,xa⟩ := cd_mul w hx ha
  exact ⟨t,ht,fun to' => ((am_zero w xa).mp to').elim nx na,
    ag_distrib w (an_swap w ay) (am_one_right w (cd_axis w hx)) xa xy⟩

theorem cd_antisymm (w : rw_marked Q e o f M D P)
    (xy : CountDvd Q e o x y) (yx : CountDvd Q e o y x) : SameRow Q x y := by
  obtain ⟨a,ha,xa⟩ := xy
  obtain ⟨b,hb,yb⟩ := yx
  rcases hs_row_cases w x o with xo|nx
  · exact am_trans xo (am_rev ((am_zero w xa).mpr (.inl xo)))
  obtain ⟨c,_,ab⟩ := cd_mul w ha hb
  obtain ⟨t,xc,_⟩ := am_total w (ad_axis w xa) c
  have unit := am_one_right w (ad_axis w xa)
  have ce := (am_cancel w nx xc unit).mpr (am_rev (am_assoc w xa ab yb xc))
  have ae := (factor_one w ha hb (am_move w ab am_refl am_refl ce)).1
  exact am_congr w unit xa am_refl (am_rev ae)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The gcd also works after simultaneous scaling. This lets us apply
    the Euclidean algorithm to the product test without assuming it. -/
def CountGCD (Q : X → X → Prop) (e o a b d : X) : Prop :=
  rc_count Q e o d ∧ CountDvd Q e o d a ∧ CountDvd Q e o d b ∧
  ∀ c k x y z, rc_count Q e o c → rc_count Q e o k →
    am_mul Q e o k a x → am_mul Q e o k b y → am_mul Q e o k d z →
      CountDvd Q e o c x → CountDvd Q e o c y → CountDvd Q e o c z

theorem count_gcd (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) : ∃ d, CountGCD Q e o a b d := by
  refine row_count_descent w
    (fun n => ∀ m, rc_count Q e o m → ∃ d, CountGCD Q e o m n d) ?_ hb a ha
  intro n hn ih m hm
  rcases hs_row_cases w n o with no|nn
  · refine ⟨m,hm,cd_self w hm,cd_zero w hm no,?_⟩
    intro c k x y z _ _ kx _ kz cx _
    exact cd_move w cx am_refl (am_congr w kx kz am_refl am_refl)
  obtain ⟨q,p,r,t,hq,nq,pr,hr,ht,rt,nt⟩ := count_remainder w hm hn nn
  obtain ⟨d,hd,dn,dr,gen⟩ := ih r hr ⟨t,ht,nt,rt⟩ n hn
  refine ⟨d,hd,cd_add w (cd_trans w dn ⟨q,hq,nq⟩) dr pr,dn,?_⟩
  intro c k x y z hc hk km kn kd cx cy
  obtain ⟨u,_,kp⟩ := cd_mul w hk (count_mul w hn hq nq)
  obtain ⟨v,hv,kr⟩ := cd_mul w hk hr
  have cu := cd_trans w cy ⟨q,hq,am_compose w kn nq kp⟩
  exact gen c k y v z hc hk kn kr kd cy (cd_diff w hc hv cu cx (ag_distrib w pr kp kr km))

theorem count_greatest (w : rw_marked Q e o f M D P) (gcd : CountGCD Q e o a b d)
    (hc : rc_count Q e o c) (ca : CountDvd Q e o c a) (cb : CountDvd Q e o c b) :
    CountDvd Q e o c d :=
  gcd.2.2.2 c e a b d hc (count_one w) am_one_left am_one_left am_one_left ca cb

theorem count_gcd_unique (w : rw_marked Q e o f M D P)
    (gd : CountGCD Q e o a b d) (gc : CountGCD Q e o a b c) : SameRow Q d c :=
  cd_antisymm w (count_greatest w gc gd.1 gd.2.1 gd.2.2.1)
    (count_greatest w gd gc.1 gc.2.1 gc.2.2.1)

theorem count_euclid (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xy : am_mul Q e o x y z) (div : CountDvd Q e o p z) :
    CountDvd Q e o p x ∨ CountDvd Q e o p y := by
  obtain ⟨d,hd,⟨k,hk,dk⟩,dx,gen⟩ := count_gcd w hp.1 hx
  rcases hp.2.2.2 d k hd hk dk with de|ke
  · obtain ⟨t,_,py⟩ := cd_mul w hp.1 hy
    exact .inr (gen p y t z y hp.1 hy (aq_comm w py (cd_axis w hy))
      (aq_comm w xy (cd_axis w hy))
      (am_move w (am_one_right w (cd_axis w hy)) am_refl (am_rev de) am_refl)
      ⟨y,hy,py⟩ div)
  exact .inl (cd_move w dx (am_congr w (am_one_right w (cd_axis w hd)) dk am_refl (am_rev ke)) am_refl)

end

section
variable {X : Type} {Q M D P A B : X → X → Prop}
variable {e o f a b p x y z : X}

/-- Divisibility reverses inclusion of the sets of multiples. The
    generator b itself tests the implication from inclusion. -/
theorem count_image_order (w : rw_marked Q e o f M D P) (hb : rc_count Q e o b) :
    CountDvd Q e o a b ↔ Inside (CountDvd Q e o b) (CountDvd Q e o a) :=
  ⟨fun ab {_} h => cd_trans w ab h,fun sub => sub (cd_self w hb)⟩

theorem count_image_inside (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a) :
    Inside (CountDvd Q e o a) (rc_count Q e o) := by
  rintro z ⟨x,hx,ax⟩
  exact count_mul w ha hx ax

theorem count_image_top (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a) :
    Inside (rc_count Q e o) (CountDvd Q e o a) ↔ SameRow Q a e := by
  constructor
  · intro full
    obtain ⟨x,hx,ax⟩ := full (count_one w)
    exact (factor_one w ha hx ax).1
  intro ae x hx
  exact ⟨x,hx,am_move w am_one_left (am_rev ae) am_refl am_refl⟩

/-- The image is proper. Every intermediate image of a count is
    either the given image or the entire counting set. -/
def CountCover (Q : X → X → Prop) (e o p : X) : Prop :=
  Inside (CountDvd Q e o p) (rc_count Q e o) ∧
  (¬ Inside (rc_count Q e o) (CountDvd Q e o p)) ∧
  ∀ a, rc_count Q e o a → Inside (CountDvd Q e o p) (CountDvd Q e o a) →
    Inside (CountDvd Q e o a) (CountDvd Q e o p) ∨ Inside (rc_count Q e o) (CountDvd Q e o a)

theorem count_image_prime (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) :
    CountPrime Q e o p ↔ CountCover Q e o p := by
  constructor
  · intro prime
    refine ⟨count_image_inside w hp,fun full => prime.2.2.1 ((count_image_top w hp).mp full),?_⟩
    intro a ha sub
    obtain ⟨b,hb,ab⟩ := (count_image_order w hp).mpr sub
    rcases prime.2.2.2 a b ha hb ab with ae|be
    · exact .inr ((count_image_top w ha).mpr ae)
    have ap := am_congr w (am_one_right w (cd_axis w ha)) ab am_refl (am_rev be)
    exact .inl (fun {_} h => cd_move w h ap am_refl)
  rintro ⟨_,proper,gap⟩
  refine ⟨hp,np,fun pe => proper ((count_image_top w hp).mpr pe),?_⟩
  intro a b ha hb ab
  have div : CountDvd Q e o a p := ⟨b,hb,ab⟩
  rcases gap a ha ((count_image_order w hp).mp div) with sub|full
  · have ap := cd_antisymm w div ((count_image_order w ha).mpr sub)
    exact .inr ((am_cancel w np (am_move w ab ap am_refl am_refl)
      (am_one_right w (cd_axis w hp))).mpr am_refl)
  exact .inl ((count_image_top w ha).mp full)

/-- An image retains every name of every output row. -/
def RowMoved (Q : X → X → Prop) (S : X → Prop) (A : X → X → Prop) (z : X) : Prop :=
  ∃ y, Moved S A y ∧ SameRow Q y z

/-- Compare a candidate T with images of S under paired contact motions.
    Only the relation and the two predicates enter this test. -/
def ImmediateRowImage (Q : X → X → Prop) (S T : X → Prop) : Prop :=
  Inside T S ∧ (¬ Inside S T) ∧
  ∀ A B, pmv_pair Q A B → Inside (RowMoved Q S A) S → Inside T (RowMoved Q S A) →
    Inside (RowMoved Q S A) T ∨ Inside S (RowMoved Q S A)

theorem count_image_action (w : rw_marked Q e o f M D P)
    (pair : pmv_pair Q A B) (ep : A e p) (z : X) :
    RowMoved Q (rc_count Q e o) A z ↔ CountDvd Q e o p z := by
  constructor
  · rintro ⟨y,⟨x,hx,xy⟩,yz⟩
    exact ⟨x,hx,am_move w (am_of (am_exact w pair) ep xy) am_refl am_refl yz⟩
  rintro ⟨x,hx,px⟩
  obtain ⟨y,xy⟩ := pair.1.1 x
  exact ⟨y,⟨x,hx,xy⟩,am_congr w (am_of (am_exact w pair) ep xy) px am_refl am_refl⟩

theorem count_action_cover (w : rw_marked Q e o f M D P)
    (pair : pmv_pair Q A B) (ep : A e p) :
    CountCover Q e o p ↔ ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) := by
  have toP := count_image_action w pair ep
  constructor
  · rintro ⟨sub,proper,gap⟩
    refine ⟨fun {z} h => sub ((toP z).mp h),
      fun full => proper (fun {z} h => (toP z).mp (full h)),?_⟩
    intro C E pc inside ac
    obtain ⟨a,ea⟩ := pc.1.1 e
    have ha : rc_count Q e o a := inside ⟨a,⟨e,count_one w,ea⟩,am_refl⟩
    have toA := count_image_action w pc ea
    rcases gap a ha (fun {z} h => (toA z).mp (ac ((toP z).mpr h))) with back|full
    · exact .inl (fun {z} h => (toP z).mpr (back ((toA z).mp h)))
    exact .inr (fun {z} h => (toA z).mpr (full h))
  rintro ⟨sub,proper,gap⟩
  refine ⟨fun {z} h => sub ((toP z).mpr h),
    fun full => proper (fun {z} h => (toP z).mpr (full h)),?_⟩
  intro a ha pa
  have hp : rc_count Q e o p := sub ⟨p,⟨e,count_one w,ep⟩,am_refl⟩
  obtain ⟨b,_,ab⟩ := pa (cd_self w hp)
  have na := fun ao => mark_live w pair ep ((am_zero w ab).mpr (.inl ao))
  obtain ⟨C,E,pair',ea⟩ := (ra_axis w (cd_axis w ha)).resolve_left na
  have pc := pmv_of pair'
  have toA := count_image_action w pc ea
  rcases gap C E pc (fun {z} h => count_image_inside w ha ((toA z).mp h))
      (fun {z} h => (toA z).mpr (pa ((toP z).mp h))) with back|full
  · exact .inl (fun {z} h => (toP z).mp (back ((toA z).mpr h)))
  exact .inr (fun {z} h => (toA z).mp (full h))

/-- A prime is exactly a possible destination of the unit under a
    motion giving an immediate proper image of the counting rows. -/
theorem count_prime_motion (w : rw_marked Q e o f M D P) :
    CountPrime Q e o p ↔ ∃ A B, pmv_pair Q A B ∧ A e p ∧
      ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) := by
  constructor
  · intro prime
    obtain ⟨A,B,pair,ep⟩ := (ra_axis w (cd_axis w prime.1)).resolve_left prime.2.1
    exact ⟨A,B,pmv_of pair,ep,(count_action_cover w (pmv_of pair) ep).mp
      ((count_image_prime w prime.1 prime.2.1).mp prime)⟩
  rintro ⟨A,B,pair,ep,test⟩
  have hp : rc_count Q e o p := test.1 ⟨p,⟨e,count_one w,ep⟩,am_refl⟩
  exact (count_image_prime w hp (mark_live w pair ep)).mpr ((count_action_cover w pair ep).mpr test)

end

#print axioms row_count_descent
#print axioms row_euclidean_generator
#print axioms CountDvd
#print axioms CountPrime
#print axioms cd_axis
#print axioms cd_mul
#print axioms cd_zero
#print axioms cd_self
#print axioms cd_move
#print axioms cd_trans
#print axioms cd_add
#print axioms cd_diff
#print axioms cd_drop
#print axioms cd_antisymm
#print axioms CountGCD
#print axioms count_gcd
#print axioms count_greatest
#print axioms count_gcd_unique
#print axioms count_euclid
#print axioms count_image_order
#print axioms count_image_inside
#print axioms count_image_top
#print axioms CountCover
#print axioms count_image_prime
#print axioms RowMoved
#print axioms ImmediateRowImage
#print axioms count_image_action
#print axioms count_action_cover
#print axioms count_prime_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
