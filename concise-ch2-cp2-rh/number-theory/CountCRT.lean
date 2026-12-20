import CountFixedRoot

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b m n p t x y : X}

/-- If t = m k is also a multiple of n, the scaled gcd of m and n
    shows that n divides k whenever the gcd is the unit. -/
theorem crt_product_dvd (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n)
    (mn : am_mul Q e o m n p) (cop : CountCoprime Q e o m n)
    (mt : CountDvd Q e o m t) (nt : CountDvd Q e o n t) : CountDvd Q e o p t := by
  obtain ⟨g,hg,gm,gn,gen⟩ := count_gcd w hm hn
  obtain ⟨k,hk,mk⟩ := mt
  obtain ⟨u,_,nk⟩ := cd_mul w hn hk
  have kg := am_move w (am_one_right w (cd_axis w hk)) am_refl (am_rev (cop g hg gm gn)) am_refl
  obtain ⟨l,hl,nl⟩ := gen n k t u k hn hk (aq_comm w mk (cd_axis w hk))
    (aq_comm w nk (cd_axis w hk)) kg nt ⟨k,hk,nk⟩
  exact ⟨l,hl,am_compose w mn nl mk⟩

/-- A common remainder modulo p gives congruence modulo every
    positive divisor of p, even when that remainder exceeds the divisor. -/
theorem crt_restrict (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mp : CountDvd Q e o m p) (xy : CongruentCount Q e o p x y) :
    CongruentCount Q e o m x y := by
  obtain ⟨q,t,r,⟨hq,hr,_,a,pq,ar⟩,ht,_,_,b,pt,br⟩ := xy
  obtain ⟨i,hi,mi⟩ := cd_trans w mp ⟨q,hq,pq⟩
  obtain ⟨j,hj,mj⟩ := cd_trans w mp ⟨t,ht,pt⟩
  exact residue_trans w hm (residue_symm (residue_add_multiple w hr hm nm hi mi (an_swap w ar)))
    (residue_add_multiple w hr hm nm hj mj (an_swap w br))

/-- Two tests on a counting gap combine into the product test. -/
theorem crt_congruence (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n)
    (nm : ¬ SameRow Q m o) (nn : ¬ SameRow Q n o)
    (mn : am_mul Q e o m n p) (cop : CountCoprime Q e o m n) :
    CongruentCount Q e o p x y ↔
      CongruentCount Q e o m x y ∧ CongruentCount Q e o n x y := by
  refine ⟨fun xy => ⟨crt_restrict w hm nm ⟨n,hn,mn⟩ xy,
    crt_restrict w hn nn ⟨m,hm,aq_comm w mn (cd_axis w hn)⟩ xy⟩,?_⟩
  rintro ⟨xm,xn⟩
  obtain ⟨hx,hy⟩ := residue_counts w hm xm
  have hp := count_mul w hm hn mn
  have np : ¬ SameRow Q p o := fun po => ((am_zero w mn).mp po).elim nm nn
  rcases rc_distance w hx hy with ⟨z,hz,xz|yz⟩
  · obtain ⟨k,hk,pk⟩ := crt_product_dvd w hm hn mn cop
      (residue_gap_dvd w hm hz xz xm) (residue_gap_dvd w hn hz xz xn)
    exact residue_add_multiple w hx hp np hk pk xz
  obtain ⟨k,hk,pk⟩ := crt_product_dvd w hm hn mn cop
    (residue_gap_dvd w hm hz yz (residue_symm xm)) (residue_gap_dvd w hn hz yz (residue_symm xn))
  exact residue_symm (residue_add_multiple w hy hp np hk pk yz)

/-- Conversely, if m = c x and n = c y, the common multiple t = n x = m y
    has c t = p. Uniqueness modulo p forces p to divide t, so c is the unit. -/
theorem crt_unique_iff (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n)
    (nm : ¬ SameRow Q m o) (nn : ¬ SameRow Q n o) (mn : am_mul Q e o m n p) :
    CountCoprime Q e o m n ↔ ∀ x y,
      CongruentCount Q e o m x y → CongruentCount Q e o n x y → CongruentCount Q e o p x y := by
  refine ⟨fun cop _ _ xm xn => (crt_congruence w hm hn nm nn mn cop).mpr ⟨xm,xn⟩,?_⟩
  rintro unique c hc ⟨x,hx,cx⟩ ⟨y,hy,cy⟩
  obtain ⟨t,ht,nx⟩ := cd_mul w hn hx
  have xc := aq_comm w cx (cd_axis w hx)
  have my := am_compose w xc cy (aq_comm w nx (cd_axis w hx))
  have tc := am_compose w nx xc (aq_comm w mn (cd_axis w hn))
  have ot := ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).1
  have op := unique o t (residue_add_multiple w (rc_null am_refl) hm nm hy my ot)
    (residue_add_multiple w (rc_null am_refl) hn nn hx nx ot)
  have pt := residue_zero_dvd w (count_mul w hm hn mn) (residue_symm op)
  have tp := cd_antisymm w ⟨c,hc,tc⟩ pt
  have nt : ¬ SameRow Q t o := fun to' =>
    ((am_zero w mn).mp ((am_zero w tc).mpr (.inl to'))).elim nm nn
  exact (am_cancel w nt tc (am_one_right w (cd_axis w ht))).mpr (am_rev tp)

/-- Scale a multiple of n which represents one modulo m by the target a. -/
theorem crt_term (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n) (nm : ¬ SameRow Q m o)
    (cop : CountCoprime Q e o n m) (ha : rc_count Q e o a) :
    ∃ u, rc_count Q e o u ∧ CongruentCount Q e o m u a ∧ CountDvd Q e o n u := by
  obtain ⟨k,hk,p,nk,pe⟩ := count_inverse w hn hm nm cop
  obtain ⟨u,hu,pa⟩ := cd_mul w (count_mul w hn hk nk) ha
  have np : CountDvd Q e o n p := ⟨k,hk,nk⟩
  exact ⟨u,hu,residue_mul_right w hm nm pe ha pa am_one_left,cd_trans w np ⟨a,ha,pa⟩⟩

theorem crt_exists (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n)
    (nm : ¬ SameRow Q m o) (nn : ¬ SameRow Q n o) (cop : CountCoprime Q e o m n)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) :
    ∃ z, rc_count Q e o z ∧ CongruentCount Q e o m z a ∧ CongruentCount Q e o n z b := by
  obtain ⟨u,hu,ua,i,hi,ni⟩ := crt_term w hm hn nm (fun c hc cn cm => cop c hc cm cn) ha
  obtain ⟨v,hv,vb,j,hj,mj⟩ := crt_term w hn hm nn cop hb
  obtain ⟨z,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  exact ⟨z,count_add w hu hv uv,
    residue_trans w hm (residue_symm (residue_add_multiple w hu hm nm hj mj uv)) ua,
    residue_trans w hn (residue_symm (residue_add_multiple w hv hn nn hi ni (an_swap w uv))) vb⟩

/-- The single pair of targets zero and one detects coprimality. -/
theorem crt_zero_one_iff (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n)
    (nm : ¬ SameRow Q m o) (nn : ¬ SameRow Q n o) :
    CountCoprime Q e o m n ↔ ∃ z, CongruentCount Q e o m z o ∧ CongruentCount Q e o n z e := by
  constructor
  · intro cop
    obtain ⟨z,_,zo,ze⟩ := crt_exists w hm hn nm nn cop (rc_null am_refl) (count_one w)
    exact ⟨z,zo,ze⟩
  rintro ⟨z,zo,ze⟩
  obtain ⟨k,hk,mk⟩ := residue_zero_dvd w hm zo
  exact (count_inverse_iff w hm hn nn).mpr ⟨k,hk,z,mk,ze⟩

/-- The Chinese remainder theorem for counting rows. The matching counts
    form a single congruence class modulo the product, with one row in
    the interval from zero up to but excluding the product. -/
theorem count_crt (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n)
    (nm : ¬ SameRow Q m o) (nn : ¬ SameRow Q n o)
    (mn : am_mul Q e o m n p) (cop : CountCoprime Q e o m n)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) :
    ∃ r, rc_count Q e o r ∧ Smaller Q e o r p ∧
      CongruentCount Q e o m r a ∧ CongruentCount Q e o n r b ∧
      ∀ y, (CongruentCount Q e o m y a ∧ CongruentCount Q e o n y b ↔ CongruentCount Q e o p y r) ∧
        (Smaller Q e o y p → CongruentCount Q e o m y a → CongruentCount Q e o n y b → SameRow Q y r) := by
  obtain ⟨z,hz,za,zb⟩ := crt_exists w hm hn nm nn cop ha hb
  have hp := count_mul w hm hn mn
  have np : ¬ SameRow Q p o := fun po => ((am_zero w mn).mp po).elim nm nn
  obtain ⟨q,r,hq,hr,rp,u,pq,ur⟩ := residue_exists w hz hp np
  have rz := residue_add_multiple w hr hp np hq pq (an_swap w ur)
  obtain ⟨rm,rn⟩ := (crt_congruence w hm hn nm nn mn cop).mp rz
  have ra := residue_trans w hm rm za
  have rb := residue_trans w hn rn zb
  refine ⟨r,hr,rp,ra,rb,?_⟩
  intro y
  have law : CongruentCount Q e o m y a ∧ CongruentCount Q e o n y b ↔
      CongruentCount Q e o p y r := by
    constructor
    · rintro ⟨ya,yb⟩
      exact (crt_congruence w hm hn nm nn mn cop).mpr
        ⟨residue_trans w hm ya (residue_symm ra),residue_trans w hn yb (residue_symm rb)⟩
    intro yr
    obtain ⟨ym,yn⟩ := (crt_congruence w hm hn nm nn mn cop).mp yr
    exact ⟨residue_trans w hm ym ra,residue_trans w hn yn rb⟩
  exact ⟨law,fun yp ya yb =>
    residue_small_eq w hp (residue_counts w hm ya).1 hr yp rp (law.mp ⟨ya,yb⟩)⟩

#print axioms crt_product_dvd
#print axioms crt_restrict
#print axioms crt_congruence
#print axioms crt_unique_iff
#print axioms crt_term
#print axioms crt_exists
#print axioms crt_zero_one_iff
#print axioms count_crt
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
