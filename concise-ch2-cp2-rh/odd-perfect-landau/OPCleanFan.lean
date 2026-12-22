import OPCleanFilter

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- First remove every cofactor containing a prime square.
    Then choose a block and repeated cofactor labels among
    the remaining marks on the same scan. -/
theorem op_clean_fan {F H L G B W J K R : X} {T : X → X → Prop}
    (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : rc_count Q e o F)
    (nf : ¬ SameRow Q F o) (df : CountDvd Q e o d F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (four : IntrinsicSum Q d d l) (hK : rc_count Q e o K) (nK : ¬ SameRow Q K o)
    (fk' : am_mul Q e o l K R)
    (cover : ∀ c, rc_count Q e o c → (¬ SameRow Q c o) → Within Q e o c R → CountDvd Q e o c F)
    (kj : am_mul Q e o K j k) (bk : Within Q e o B k)
    (hH : rc_count Q e o H) (hL : rc_count Q e o L)
    (hG : rc_count Q e o G) (hB : rc_count Q e o B) (hh : rc_count Q e o h)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (HL : am_mul Q e o H L h) (GB : am_mul Q e o G B h)
    (dbl : IntrinsicSum Q h h j) (jj : IntrinsicSum Q j j J) (pow : rpow_at Q e o a J W)
    (resp : ∀ p l l', T p l → SameRow Q l l' → T p l')
    (choose : ∀ z, rc_count Q e o z → (¬ SameRow Q z o) → Within Q e o z W →
      ∃ p l q, T p l ∧ OPNestHit Q e o F k v p q ∧ CountPrime Q e o p ∧ Within Q e o p a ∧
        OPResidueBand Q e o L l ∧ OPResidueBand Q e o B q ∧ ¬ CountDvd Q e o p z) :
    ∃ l S y, OPResidueBand Q e o L l ∧ OPRowProduct Q e o S H y ∧
      ∀ p, S p → T p l ∧ ∃ q R z, OPResidueBand Q e o B q ∧ OPNestHit Q e o F k v p q ∧
        OPRowProduct Q e o R G z ∧ (∀ r, R r → OPNestHit Q e o F k v r q) ∧
        OPClean Q e o q := by
  have hj := count_add w hh hh dbl
  obtain ⟨n,jn⟩ := (an_group w).reversible.toProbeSum.total J e
  let A := fun p q => OPResidueBand Q e o B q ∧ ∃ l, OPResidueBand Q e o L l ∧ T p l
  obtain ⟨U,z,prod,marks⟩ := op_crowd_many (A := fun p =>
    ∃ q, OPResidueBand Q e o B q ∧ OPNestHit Q e o F k v p q ∧ A p q)
    w (count_add w hj hj jj) ha na pow jn (fun x hx nx lim => by
      obtain ⟨p,l,q,hit,second,hp,pa,band,range,miss⟩ := choose x hx nx lim
      exact ⟨p,⟨q,range,second,range,l,band,hit⟩,hp,pa,miss⟩)
  obtain ⟨U',i,x,rows,large,each⟩ := op_clean_filter (A := A) w two hf nf df fk uv
    four hK nK fk' cover hj kj bk jj prod
    ⟨e,count_one w,am_one_live w,jn⟩ (fun p up => (marks p up).1)
  let clean := fun p q => OPNestHit Q e o F k v p q ∧ OPClean Q e o q
  let good : X → Prop := fun p => ∃ q R y, OPResidueBand Q e o B q ∧ clean p q ∧
    OPRowProduct Q e o R G y ∧ ∀ r, R r → clean r q
  have lab : ∀ p q q', clean p q → SameRow Q q q' → clean p q' := by
    rintro p q q' ⟨⟨hp,vp,l,b,s,m,band,fl,bb,se,pq⟩,miss⟩ eq
    exact ⟨⟨hp,vp,l,b,s,m,band,fl,bb,se,am_move w pq am_refl eq am_refl⟩,
      fun c a hc cc hit => miss c a hc cc (cd_move w hit am_refl (am_rev eq))⟩
  obtain ⟨V,b,t,rest,hb,kept⟩ := op_crowd_fan_prune (B := good) w hG hB hh GB dbl rows large lab
    (fun q R y band part all p hit => ⟨q,R,y,band,hit,part,all⟩)
    (fun p up => by
      obtain ⟨q,_,hit,old,miss⟩ := each p up
      exact ⟨q,old.1,hit,miss⟩)
  obtain ⟨l,S,s,band,part,sub⟩ := op_crowd_band w hH hL HL rest hb resp
    (fun p vp => by
      obtain ⟨_,_,_,old,_⟩ := each p (kept p vp).1
      exact old.2)
  refine ⟨l,S,s,band,part,?_⟩
  intro p sp
  obtain ⟨q,R,y,range,hit,rows,all⟩ := (kept p (sub p sp).1).2
  exact ⟨(sub p sp).2,q,R,y,range,hit.1,rows,fun r rr => (all r rr).1,hit.2⟩

#print axioms op_clean_fan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
