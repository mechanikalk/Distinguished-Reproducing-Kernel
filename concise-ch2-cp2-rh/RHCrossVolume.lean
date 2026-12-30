import RHCrossFraction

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

/-- Relative to E the bracket is [X,Y] = ν(E,X,Y). The same four
    volumes work on a transverse plane and on the quotient by E. -/
def LineCross (Q : X → X → Prop) (e o : X)
    (ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop)
    (E A B C F : X × X × X) (r : X) : Prop :=
  ∃ a b c d, ν E C A a ∧ ν E F B b ∧ ν E C B c ∧ ν E F A d ∧ CrossFraction Q e o a b c d r

theorem cross_at (w : rw_marked Q e o f M D P) (law : AlternatingVolume Q e o ν)
    (ca : ν E C A a) (fb : ν E F B b) (cb : ν E C B c) (fa : ν E F A d) :
    LineCross Q e o ν E A B C F r ↔ CrossFraction Q e o a b c d r := by
  constructor
  · rintro ⟨_,_,_,_,i,j,k,l,h⟩
    exact fraction_change w (law.2.1 i ca) (law.2.1 j fb) (law.2.1 k cb) (law.2.1 l fa) h
  exact fun h => ⟨a,b,c,d,ca,fb,cb,fa,h⟩

theorem cross_domain (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (he : hp_axes Q e E) (ha : hp_axes Q e A) (hb : hp_axes Q e B)
    (hc : hp_axes Q e C) (hf : hp_axes Q e F) :
    (∃ r, LineCross Q e o (hp_det Q e o) E A B C F r) ↔
      ¬ hp_det Q e o E C B o ∧ ¬ hp_det Q e o E F A o := by
  obtain ⟨a,ca⟩ := hp_det_total w he hc ha
  obtain ⟨b,fb⟩ := hp_det_total w he hf hb
  obtain ⟨c,cb⟩ := hp_det_total w he hc hb
  obtain ⟨d,fa⟩ := hp_det_total w he hf ha
  have test := fraction_domain w (hp_det_axis w ca) (hp_det_axis w fb) (hp_det_axis w cb) (hp_det_axis w fa)
  have at' := fun r => cross_at (r:=r) w (det_volume w) ca fb cb fa
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨nc,nd⟩ := test.mp ⟨r,(at' r).mp h⟩
    exact ⟨fun z => nc (hp_det_unique w cb z),fun z => nd (hp_det_unique w fa z)⟩
  rintro ⟨nc,nd⟩
  have no {U V : X × X × X} {i : X} (h : hp_det Q e o E U V i) (n : ¬ hp_det Q e o E U V o) :
      ¬ SameRow Q i o := by
    intro eq
    have io : i = o := pin (rw_exact pin (am_null w)) eq
    subst i
    exact n h
  obtain ⟨r,h⟩ := test.mpr ⟨no cb nc,no fa nd⟩
  exact ⟨r,(at' r).mpr h⟩

theorem cross_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (one : LineCross Q e o (hp_det Q e o) E A B C F r)
    (two : LineCross Q e o (hp_det Q e o) E A B C F s) : r = s := by
  obtain ⟨_,_,_,_,ca,fb,cb,fa,_,_,ab,cd,nj,rj⟩ := one
  have sj := ((fraction_at w ab cd).mp ((cross_at w (det_volume w) ca fb cb fa).mp two)).2
  have hj := am_closed w cd (hp_det_axis w fa)
  exact pin (rw_exact pin (ad_axis w sj)) ((am_cancel w nj
    (aq_comm w rj hj) (aq_comm w sj hj)).mpr am_refl)

theorem cross_transport (w : rw_marked Q e o f M D P) (law : AlternatingVolume Q e o ν)
    (he : hp_axes Q e E) (ha : hp_axes Q e A) (hb : hp_axes Q e B)
    (hc : hp_axes Q e C) (hf : hp_axes Q e F)
    (ij : am_mul Q e o i j m) (kl : am_mul Q e o k l m) (nm : ¬ SameRow Q m o)
    (rj : Aligned Q e j) (rl : Aligned Q e l)
    (one : ∀ {a u}, hp_det Q e o E C A a → am_mul Q e o i a u → ν E' C' A' u)
    (two : ∀ {b u}, hp_det Q e o E F B b → am_mul Q e o j b u → ν E' F' B' u)
    (three : ∀ {c u}, hp_det Q e o E C B c → am_mul Q e o k c u → ν E' C' B' u)
    (four : ∀ {d u}, hp_det Q e o E F A d → am_mul Q e o l d u → ν E' F' A' u) :
    LineCross Q e o (hp_det Q e o) E A B C F r ↔ LineCross Q e o ν E' A' B' C' F' r := by
  obtain ⟨a,ca⟩ := hp_det_total w he hc ha
  obtain ⟨b,fb⟩ := hp_det_total w he hf hb
  obtain ⟨c,cb⟩ := hp_det_total w he hc hb
  obtain ⟨d,fa⟩ := hp_det_total w he hf ha
  obtain ⟨_,ia,_⟩ := am_total w (ad_axis w ij) a
  obtain ⟨_,jb,_⟩ := am_total w rj b
  obtain ⟨_,kc,_⟩ := am_total w (ad_axis w kl) c
  obtain ⟨_,ld,_⟩ := am_total w rl d
  exact (cross_at w (det_volume w) ca fb cb fa).trans
    ((fraction_scale w ij kl nm ia jb kc ld (hp_det_axis w ca) (hp_det_axis w cb)).trans
    (cross_at w law (one ca ia) (two fb jb) (three cb kc) (four fa ld)).symm)

theorem cross_volume (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (law : AlternatingVolume Q e o ν) (unit : ν (e,o,o) (o,e,o) (o,o,e) l) (nl : ¬ SameRow Q l o)
    (he : hp_axes Q e E) (ha : hp_axes Q e A) (hb : hp_axes Q e B)
    (hc : hp_axes Q e C) (hf : hp_axes Q e F) :
    LineCross Q e o (hp_det Q e o) E A B C F r ↔ LineCross Q e o ν E A B C F r := by
  obtain ⟨val,rl,h,scale⟩ := volume_classification w pin law
  have eq := (h l).mp unit
  subst val
  obtain ⟨_,ll,_⟩ := am_total w rl l
  exact cross_transport w law he ha hb hc hf ll ll (aq_live w ll nl nl) rl rl
    (fun h => (scale _ _ _ _ _ h).mpr) (fun h => (scale _ _ _ _ _ h).mpr)
    (fun h => (scale _ _ _ _ _ h).mpr) (fun h => (scale _ _ _ _ _ h).mpr)

theorem cross_matrix (w : rw_marked Q e o f M D P)
    (det : hp_det Q e o G H I l) (nl : ¬ SameRow Q l o)
    (he : hp_axes Q e E) (ha : hp_axes Q e A) (hb : hp_axes Q e B)
    (hc : hp_axes Q e C) (hf : hp_axes Q e F)
    (ex : hp_mulVec Q e o G H I E E') (ax : hp_mulVec Q e o G H I A A')
    (bx : hp_mulVec Q e o G H I B B') (cx : hp_mulVec Q e o G H I C C')
    (fx : hp_mulVec Q e o G H I F F') :
    LineCross Q e o (hp_det Q e o) E A B C F r ↔ LineCross Q e o (hp_det Q e o) E' A' B' C' F' r := by
  have rl := hp_det_axis w det
  obtain ⟨_,ll,_⟩ := am_total w rl l
  exact cross_transport w (det_volume w) he ha hb hc hf ll ll (aq_live w ll nl nl) rl rl
    (fun h => hp_volume_mulVec w det h ex cx ax) (fun h => hp_volume_mulVec w det h ex fx bx)
    (fun h => hp_volume_mulVec w det h ex cx bx) (fun h => hp_volume_mulVec w det h ex fx ax)

#print axioms LineCross
#print axioms cross_at
#print axioms cross_domain
#print axioms cross_unique
#print axioms cross_transport
#print axioms cross_volume
#print axioms cross_matrix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
