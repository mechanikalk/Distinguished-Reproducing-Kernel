import OPBox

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

/-- A digit i places l·u at z·i plus a remainder below z. -/
def OPQuarter (Q : X → X → Prop) (e o l z u i : X) : Prop :=
  ∃ t b a, am_mul Q e o l u t ∧ am_mul Q e o z i b ∧ rc_count Q e o a ∧
    Smaller Q e o a z ∧ IntrinsicSum Q b a t

/-- Matching digits give both scaled values the same starting row. -/
theorem op_quarter_match (w : rw_marked Q e o f M D P)
    (xi : OPQuarter Q e o l z x i) (yi : OPQuarter Q e o l z y i) :
    ∃ p, (∃ t a, am_mul Q e o l x t ∧ rc_count Q e o a ∧
        Smaller Q e o a z ∧ IntrinsicSum Q p a t) ∧
      ∃ s b, am_mul Q e o l y s ∧ rc_count Q e o b ∧
        Smaller Q e o b z ∧ IntrinsicSum Q p b s := by
  obtain ⟨t,p,a,lx,zp,ha,az,pa⟩ := xi
  obtain ⟨s,q,b,ly,zq,hb,bz,qb⟩ := yi
  have qp := am_congr w zq zp am_refl am_refl
  exact ⟨p,⟨t,a,lx,ha,az,pa⟩,s,b,ly,hb,bz,(ag_rows w qp am_refl am_refl).mp qb⟩

/-- Adding two scaled intervals adds their starting rows and
    doubles the strict remainder bound. -/
theorem op_quarter_add (w : rw_marked Q e o f M D P)
    (zz : IntrinsicSum Q z z m) (pq : IntrinsicSum Q p q r)
    (xy : IntrinsicSum Q x y u)
    (left : ∃ t a, am_mul Q e o l x t ∧ rc_count Q e o a ∧
      Smaller Q e o a z ∧ IntrinsicSum Q p a t)
    (right : ∃ s b, am_mul Q e o l y s ∧ rc_count Q e o b ∧
      Smaller Q e o b z ∧ IntrinsicSum Q q b s) :
    ∃ v c, am_mul Q e o l u v ∧ rc_count Q e o c ∧
      Smaller Q e o c m ∧ IntrinsicSum Q r c v := by
  obtain ⟨t,a,lx,ha,⟨g,hg,ng,ag⟩,pa⟩ := left
  obtain ⟨s,b,ly,hb,⟨h,hh,_,bh⟩,qb⟩ := right
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,ab⟩ := plus a b
  obtain ⟨k,gh⟩ := plus g h
  obtain ⟨d,hd,de⟩ := (rc_cases hg).resolve_left ng
  obtain ⟨j,dh⟩ := plus d h
  have nk := roc_live w (count_add w hd hh dh)
    (bezout_translate w de (an_swap w dh) (an_swap w gh))
  obtain ⟨v,lu,_⟩ := am_total w (ad_axis w lx) u
  exact ⟨v,c,lu,count_add w ha hb ab,
    ⟨k,count_add w hg hh gh,nk,raq_medial w ag bh ab gh zz⟩,
    raq_medial w pa qb pq ab (ag_distrib w xy lx ly lu)⟩

/-- Scaling both divisions scales their common remainder and modulus. -/
theorem op_quarter_scale (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (lz : am_mul Q e o l z m) (lx : am_mul Q e o l x u)
    (ly : am_mul Q e o l y v) (xy : CongruentCount Q e o z x y) :
    CongruentCount Q e o m u v := by
  obtain ⟨i,j,r,⟨hi,hr,rz,a,zi,ar⟩,hj,_,_,b,zj,br⟩ := xy
  obtain ⟨s,hs,lr⟩ := cd_mul w hl hr
  obtain ⟨p,la,_⟩ := am_total w (cd_axis w hl) a
  obtain ⟨q,lb,_⟩ := am_total w (cd_axis w hl) b
  have sm := op_growth_three_scale w hl nl rz lr lz
  exact ⟨i,j,s,⟨hi,hs,sm,p,am_compose w lz zi la,ag_distrib w ar la lr lx⟩,
    hj,hs,sm,q,am_compose w lz zj lb,ag_distrib w br lb lr ly⟩

#print axioms OPQuarter
#print axioms op_quarter_match
#print axioms op_quarter_add
#print axioms op_quarter_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
