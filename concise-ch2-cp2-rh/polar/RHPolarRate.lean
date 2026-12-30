import RHPolarJacobian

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- The constant and linear coefficients of the product
    (x + t u)(y + t v) modulo t². -/
def PolarProduct (Q : X → X → Prop) (e o x u y v z l : X) :=
  am_mul Q e o x y z ∧ ∃ a b, am_mul Q e o u y a ∧ am_mul Q e o x v b ∧ IntrinsicSum Q a b l

/-- The two logarithmic rates add. This identity needs no division. -/
theorem polar_product (w : rw_marked Q e o f M D P)
    (xy : am_mul Q e o x y z) (ax : am_mul Q e o a x u)
    (by' : am_mul Q e o b y v) (ab : IntrinsicSum Q a b c) :
    PolarProduct Q e o x u y v z l ↔ am_mul Q e o c z l := by
  have rc := an_sum_axis w (ad_axis w ax) (ad_axis w by') ab
  obtain ⟨i,az,_⟩ := am_total w (ad_axis w ax) z
  obtain ⟨j,bz,_⟩ := am_total w (ad_axis w by') z
  have uy := am_compose w ax xy az
  have xv := raq_cross w by' xy bz
  constructor
  · rintro ⟨_,_,_,uy',xv',ij⟩
    obtain ⟨q,cq,_⟩ := am_total w rc z
    have iq := ad_right w (an_group w) ab az bz cq
    have ij' := (ag_rows w (am_congr w uy' uy am_refl am_refl)
      (am_congr w xv' xv am_refl am_refl) am_refl).mp ij
    exact am_move w cq am_refl am_refl ((an_group w).single iq ij')
  exact fun cl => ⟨xy,i,j,uy,xv,ad_right w (an_group w) ab az bz cl⟩

/-- Differentiate the three multiplications in S³ C. Here C' = T,
    S' = C in the unit-area parameter. H is the rate per doubled
    parameter, so its doubling acts on the unscaled product. -/
def PolarRate (Q : X → X → Prop) (e o s c t z h : X) :=
  ∃ i j p q u l, PolarProduct Q e o s c s c i p ∧
    PolarProduct Q e o s c i p j q ∧ PolarProduct Q e o j q c t z u ∧
    IntrinsicSum Q h h l ∧ am_mul Q e o l z u

/-- The rate is forced by the coefficient equations. The cube and the
    following linear factor contribute separately. -/
theorem polar_rate_iff (w : rw_marked Q e o f M D P)
    (ss : am_mul Q e o s s i) (si : am_mul Q e o s i j) (jc : am_mul Q e o j c z)
    (nz : ¬ SameRow Q z o) (cs : am_mul Q e o a s c) (tc : am_mul Q e o b c t)
    (aa : IntrinsicSum Q a a p) (ap : IntrinsicSum Q a p q) (qb : IntrinsicSum Q q b k) :
    PolarRate Q e o s c t z h ↔ IntrinsicSum Q h h k := by
  have ra := ad_axis w cs
  have rp := an_sum_axis w ra ra aa
  have rq := an_sum_axis w ra rp ap
  have rk := an_sum_axis w rq (ad_axis w tc) qb
  constructor
  · rintro ⟨i',j',p',q',u,l,one,two,three,hh,lz⟩
    have pi' := (polar_product w one.1 cs cs aa).mp one
    have qj' := (polar_product w two.1 cs pi' ap).mp two
    have kz := (polar_product w three.1 qj' tc qb).mp three
    have rz := am_closed w jc (am_closed w cs (ad_axis w ss))
    have lk := (am_cancel w nz (aq_comm w lz rz) (aq_comm w kz rz)).mpr am_refl
    exact (ag_rows w am_refl am_refl lk).mp hh
  intro hh
  obtain ⟨p',pi',_⟩ := am_total w rp i
  obtain ⟨q',qj',_⟩ := am_total w rq j
  obtain ⟨u,kz,_⟩ := am_total w rk z
  exact ⟨i,j,p',q',u,k,(polar_product w ss cs cs aa).mpr pi',
    (polar_product w si cs pi' ap).mpr qj',(polar_product w jc qj' tc qb).mpr kz,hh,kz⟩

#print axioms PolarProduct
#print axioms polar_product
#print axioms PolarRate
#print axioms polar_rate_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
