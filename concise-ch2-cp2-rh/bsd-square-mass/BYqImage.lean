import BYpModel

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Divisibility by m is read at n by testing u² with an arbitrary
    power of q. The test is made on every count u, including zero. -/
def BYqImage (Q : X → X → Prop) (e o q m n : X) : Prop :=
  ∀ u v, rc_count Q e o u → am_mul Q e o u u v →
    (CountDvd Q e o m u ↔ ∃ i a b, rpow_at Q e o q i a ∧
      am_mul Q e o v a b ∧ CountDvd Q e o n b)

/-- A pure power of q puts no condition on u. -/
theorem byq_image_base (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (pow : rpow_at Q e o q i n) :
    BYqImage Q e o q e n := by
  intro u v hu uu
  have hn := bmo_count w hq pow
  have hv := count_mul w hu hu uu
  obtain ⟨b,_,vn⟩ := cd_mul w hv hn
  exact ⟨fun _ => ⟨i,n,b,pow,vn,v,hv,aq_comm w vn (cd_axis w hn)⟩,
    fun _ => ⟨u,hu,am_one_left⟩⟩

/-- The two tests at u = m and u = r force the same source row. -/
theorem byq_image_unique (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hr : rc_count Q e o r)
    (left : BYqImage Q e o q m n) (right : BYqImage Q e o q r n) :
    SameRow Q m r := by
  obtain ⟨a,_,mm⟩ := cd_mul w hm hm
  obtain ⟨b,_,rr⟩ := cd_mul w hr hr
  exact cd_antisymm w ((left r b hr rr).mpr ((right r b hr rr).mp (cd_self w hr)))
    ((right m a hm mm).mpr ((left m a hm mm).mp (cd_self w hm)))

/-- No new prime occurs on passing from q to any of its powers. -/
theorem byq_image_avoid (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hq : rc_count Q e o q)
    (pq : ¬ CountDvd Q e o p q) (pow : rpow_at Q e o q i a) :
    ¬ CountDvd Q e o p a := by
  refine rpow_induct pow (fun _ d => ¬ CountDvd Q e o p d) ?_ ?_
  · rintro _ d _ de ⟨b,hb,pb⟩
    exact hp.2.2.1 (factor_one w hp.1 hb (am_move w pb am_refl am_refl de)).1
  intro _ _ a d prev ih _ qa div
  exact ih ((count_euclid w hp hq (bmo_count w hq prev) qa div).resolve_left pq)

/-- Testing the source m itself confines the primes of n to m and q. -/
theorem byq_image_fresh (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (hm : rc_count Q e o m) (image : BYqImage Q e o q m n)
    (hp : CountPrime Q e o p) (pq : ¬ CountDvd Q e o p q) (pm : ¬ CountDvd Q e o p m) :
    ¬ CountDvd Q e o p n := by
  intro pn
  obtain ⟨v,hv,mm⟩ := cd_mul w hm hm
  obtain ⟨i,a,b,pow,va,nb⟩ := (image m v hm mm).mp (cd_self w hm)
  have pv := (count_euclid w hp hv (bmo_count w hq pow) va (cd_trans w pn nb)).resolve_right
    (byq_image_avoid w hp hq pq pow)
  exact pm ((count_euclid w hp hm hm mm pv).resolve_left pm)

/-- A divisor of a prime power is coprime to every count missing that prime. -/
theorem byq_image_coprime (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k d)
    (cd : CountDvd Q e o c d) (pi' : ¬ CountDvd Q e o p i) :
    CountCoprime Q e o c i := by
  intro z hz zc zi
  refine (hs_row_cases w z e).resolve_right ?_
  intro ne
  have nz : ¬ SameRow Q z o := fun zo => pi' (cd_trans w (cd_zero w hp.1 zo) zi)
  obtain ⟨r,hr,rz⟩ := count_prime_factor w hz nz ne
  have pr := bnp_power_prime w hp pow hr (cd_trans w rz (cd_trans w zc cd))
  exact pi' (cd_move w (cd_trans w rz zi) (am_rev pr) am_refl)

/-- Cancel a common live factor in a divisibility witness. -/
theorem byq_image_cancel (w : rw_marked Q e o f M D P)
    (np : ¬ SameRow Q p o) (hr : rc_count Q e o r)
    (pr : am_mul Q e o p r g) (pv : am_mul Q e o p v b)
    (div : CountDvd Q e o g b) : CountDvd Q e o r v := by
  obtain ⟨i,hi,gi⟩ := div
  obtain ⟨t,_,ri⟩ := cd_mul w hr hi
  have tv := (am_cancel w np (bhc_assoc w pr ri gi) pv).mpr am_refl
  exact ⟨i,hi,am_move w ri am_refl am_refl tv⟩

/-- If d is a power of p and d² divides p u², then d divides u.
    At d = p a the first cancellation forces p to divide u. Writing
    u = p l, the next cancellation leaves a² dividing p l². -/
theorem byq_image_root (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k d)
    (hu : rc_count Q e o u) (uu : am_mul Q e o u u v)
    (dd : am_mul Q e o d d g) (pv : am_mul Q e o p v b)
    (div : CountDvd Q e o g b) : CountDvd Q e o d u := by
  refine rpow_induct pow (fun _ d => ∀ u v g b, rc_count Q e o u →
    am_mul Q e o u u v → am_mul Q e o d d g → am_mul Q e o p v b →
    CountDvd Q e o g b → CountDvd Q e o d u) ?_ ?_ u v g b hu uu dd pv div
  · intro _ d _ de u v g b hu _ _ _ _
    exact ⟨u,hu,am_move w am_one_left (am_rev de) am_refl am_refl⟩
  intro _ _ a d prev ih _ pa u v g b hu uu dd pv div
  have ha := bmo_count w hp.1 prev
  obtain ⟨z,hz,aa⟩ := cd_mul w ha ha
  obtain ⟨j,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨r,hr,pz⟩ := cd_mul w hp.1 hz
  have pr := bhc_assoc w pp pz (aq_quad w pa pa pp aa dd)
  have rv := byq_image_cancel w hp.2.1 hr pr pv div
  have hit := count_euclid w hp hu hu uu (cd_trans w ⟨z,hz,pz⟩ rv)
  obtain ⟨l,hl,pl⟩ := hit.elim (fun h => h) (fun h => h)
  obtain ⟨s,hs,ll⟩ := cd_mul w hl hl
  obtain ⟨t,_,ps⟩ := cd_mul w hp.1 hs
  have pt := bhc_assoc w pp ps (aq_quad w pl pl pp ll uu)
  have zt := byq_image_cancel w hp.2.1 hz pz pt rv
  obtain ⟨i,hi,ai⟩ := ih l s z t hl ll aa ps zt
  exact ⟨i,hi,am_compose w pa ai pl⟩

/-- Either allowed exponent of p in c gives the same square test. -/
theorem byq_image_square (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k d)
    (hu : rc_count Q e o u) (uu : am_mul Q e o u u v)
    (hc : rc_count Q e o c) (dd : am_mul Q e o d d g)
    (choice : SameRow Q c g ∨ am_mul Q e o p c g) :
    CountDvd Q e o d u ↔ CountDvd Q e o c v := by
  constructor
  · rintro ⟨l,hl,dl⟩
    obtain ⟨s,hs,ll⟩ := cd_mul w hl hl
    have cg : CountDvd Q e o c g := choice.elim
      (fun eq => cd_move w (cd_self w hc) am_refl eq)
      (fun pc => ⟨p,hp.1,aq_comm w pc (cd_axis w hc)⟩)
    exact cd_trans w cg ⟨s,hs,aq_quad w dl dl dd ll uu⟩
  intro cv
  have hv := count_mul w hu hu uu
  obtain ⟨b,_,pv⟩ := cd_mul w hp.1 hv
  refine byq_image_root w hp pow hu uu dd pv ?_
  rcases choice with eq|pc
  · exact cd_trans w (cd_move w cv eq am_refl) ⟨p,hp.1,aq_comm w pv (cd_axis w hv)⟩
  obtain ⟨l,hl,cl⟩ := cv
  exact ⟨l,hl,am_compose w pc cl pv⟩

/-- A fresh prime can be adjoined with either of the two allowed
    exponents. The same power of q witnesses each direction. -/
theorem byq_image_step (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (hm : rc_count Q e o m) (hn : rc_count Q e o n)
    (image : BYqImage Q e o q m n) (hp : CountPrime Q e o p)
    (pq : ¬ CountDvd Q e o p q) (pm : ¬ CountDvd Q e o p m)
    (pow : rpow_at Q e o p k d) (_nk : ¬ SameRow Q k o)
    (hc : rc_count Q e o c) (dd : am_mul Q e o d d g)
    (choice : SameRow Q c g ∨ am_mul Q e o p c g)
    (dm : am_mul Q e o d m x) (cn : am_mul Q e o c n y) :
    BYqImage Q e o q x y := by
  have hd := bmo_count w hp.1 pow
  have pn := byq_image_fresh w hq hm image hp pq pm
  have cg : CountDvd Q e o c g := choice.elim
    (fun eq => cd_move w (cd_self w hc) am_refl eq)
    (fun pc => ⟨p,hp.1,aq_comm w pc (cd_axis w hc)⟩)
  obtain ⟨j,kj⟩ := (an_group w).reversible.toProbeSum.total k k
  have pg := rpow_add w pow pow kj dd
  intro u v hu uu
  have square := byq_image_square w hp pow hu uu hc dd choice
  have hv := count_mul w hu hu uu
  constructor
  · intro xu
    have du := cd_trans w (show CountDvd Q e o d x from ⟨m,hm,dm⟩) xu
    have mu := cd_trans w (show CountDvd Q e o m x from ⟨d,hd,aq_comm w dm (cd_axis w hm)⟩) xu
    obtain ⟨i,a,b,qa,va,nb⟩ := (image u v hu uu).mp mu
    have cb := cd_trans w (square.mp du)
      (show CountDvd Q e o v b from ⟨a,bmo_count w hq qa,va⟩)
    exact ⟨i,a,b,qa,va,crt_product_dvd w hc hn cn (byq_image_coprime w hp pg cg pn) cb nb⟩
  rintro ⟨i,a,b,qa,va,yb⟩
  have cb := cd_trans w (show CountDvd Q e o c y from ⟨n,hn,cn⟩) yb
  have nb := cd_trans w (show CountDvd Q e o n y from ⟨c,hc,aq_comm w cn (cd_axis w hn)⟩) yb
  have mu := (image u v hu uu).mpr ⟨i,a,b,qa,va,nb⟩
  have ha := bmo_count w hq qa
  have cop := byq_image_coprime w hp pg cg (byq_image_avoid w hp hq pq qa)
  have cv := bf_count_cancel w hc ha hv cop (aq_comm w va (cd_axis w ha)) cb
  exact crt_product_dvd w hd hm dm (byq_image_coprime w hp pow (cd_self w hd) pm)
    (square.mpr cv) mu

#print axioms BYqImage
#print axioms byq_image_base
#print axioms byq_image_unique
#print axioms byq_image_avoid
#print axioms byq_image_fresh
#print axioms byq_image_coprime
#print axioms byq_image_cancel
#print axioms byq_image_root
#print axioms byq_image_square
#print axioms byq_image_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
