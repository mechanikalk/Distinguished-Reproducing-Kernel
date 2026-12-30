import RHBasisAdjacent
import RHContactProduct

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
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- The upper row is related to the previous central coefficient
    by the factor (n+j)(n+j+1), even when j=n. -/
theorem basis_adjacent_upper (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hm : rc_count Q e o m) (mn : IntrinsicSum Q m e n)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j) (jk : IntrinsicSum Q j e k)
    (ns : IntrinsicSum Q n j s) (sh : IntrinsicSum Q s e h)
    (prod : am_mul Q e o j k u) (sa : am_mul Q e o s h a)
    (high : BasisScaled Q e o n j x) (prev : BasisScaled Q e o m i c)
    (ux : am_mul Q e o u x y) (ac : am_mul Q e o a c z) :
    IntrinsicSum Q y z o := by
  have hn := rc_succ hm mn
  have rn := am_star_axis w (rc_self w hn)
  have rh := an_sum_axis w (ad_axis w sa) am_unit sh
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨v,nv⟩ := add n e
  obtain ⟨p,ni⟩ := add n i
  obtain ⟨q,rq,qi,_⟩ := ah_subtract w rn (am_star_axis w (rc_self w hi))
  obtain ⟨r,first⟩ := basis_scaled_total w pin hn hi
  obtain ⟨g,qr,_⟩ := am_total w rq r
  have sc := basis_adjacent w pin hm mn hi (an_swap w qi) ni
    ((rc_add_step w ij ni).mp ns) first prev qr
  have hg := contact_path w (aq_comm w sa rh) sc ac
  have jq := an_swap w ((rc_add_step w ij qi).mpr nv)
  have jv := (rc_add_step w nv (an_swap w ns)).mpr sh
  obtain ⟨_,hq,_⟩ := am_total w rh q
  exact basis_scaled_step w pin hn hi ij jk nv jq jv (aq_comm w hq rq) prod first high
    (am_compose w hq qr hg) ux

/-- The lower row uses (n−j)(n−j−1). Its two possible zero factors
    are carried through the identity without cancellation. -/
theorem basis_adjacent_lower (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hl : rc_count Q e o l) (lm : IntrinsicSum Q l e m) (mn : IntrinsicSum Q m e n)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j) (jk : IntrinsicSum Q j e k)
    (jd : IntrinsicSum Q j d n) (td : IntrinsicSum Q t e d)
    (prod : am_mul Q e o j k u) (dp : am_mul Q e o d t p)
    (low : BasisScaled Q e o l j x) (prev : BasisScaled Q e o m i c)
    (ux : am_mul Q e o u x y) (pc : am_mul Q e o p c z) :
    IntrinsicSum Q y z o := by
  have hm := rc_succ hl lm
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,ji⟩ := add i d
  have qn := (rc_add_step w ij (an_swap w ji)).mp (an_swap w jd)
  have id' := (ag_rows w am_refl am_refl (rc_injective w qn mn am_refl)).mp ji
  obtain ⟨b,jb⟩ := add j t
  have bn := (rc_add_step w td jb).mp jd
  have jt := (ag_rows w am_refl am_refl (rc_injective w bn mn am_refl)).mp jb
  obtain ⟨v,jv⟩ := add j m
  obtain ⟨a,mi⟩ := add m i
  obtain ⟨r,first⟩ := basis_scaled_total w pin hl hi
  obtain ⟨g,dc,_⟩ := am_total w (ad_axis w dp) c
  have vr := basis_adjacent w pin hl lm hi id' mi
    ((rc_add_step w ij mi).mp (an_swap w jv)) prev first dc
  have rt := az_diff_axis w (am_star_axis w (rc_self w (rc_succ hi ij)))
    (am_star_axis w (rc_self w hm)) jt
  have tg := contact_path w (aq_comm w dp rt) dc pc
  obtain ⟨_,tv,_⟩ := am_total w rt v
  exact basis_scaled_step w pin hl hi ij jk lm jt jv tv prod first low
    (am_compose w tv vr tg) ux

/-- Multiply three successive band coefficients by u=j(j+1).
    Compare them against the same previous central coefficient c. -/
theorem basis_adjacent_triple {U V W A B C : X}
    (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hl : rc_count Q e o l) (lm : IntrinsicSum Q l e m) (mn : IntrinsicSum Q m e n)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j) (jk : IntrinsicSum Q j e k)
    (jd : IntrinsicSum Q j d n) (ns : IntrinsicSum Q n j s)
    (td : IntrinsicSum Q t e d) (sh : IntrinsicSum Q s e h)
    (prod : am_mul Q e o j k u) (sa : am_mul Q e o s h a)
    (db : am_mul Q e o d s b) (dp : am_mul Q e o d t p)
    (high : BasisScaled Q e o n j x) (mid : BasisScaled Q e o m j y)
    (low : BasisScaled Q e o l j z) (prev : BasisScaled Q e o m i c)
    (ux : am_mul Q e o u x U) (uy : am_mul Q e o u y V) (uz : am_mul Q e o u z W)
    (ac : am_mul Q e o a c A) (bc : am_mul Q e o b c B) (pc : am_mul Q e o p c C) :
    IntrinsicSum Q U A o ∧ IntrinsicSum Q V B o ∧ IntrinsicSum Q W C o :=
  ⟨basis_adjacent_upper w pin (rc_succ hl lm) mn hi ij jk ns sh prod sa high prev ux ac,
    basis_scaled_step w pin (rc_succ hl lm) hi ij jk mn jd (an_swap w ns) db prod prev mid bc uy,
    basis_adjacent_lower w pin hl lm mn hi ij jk jd td prod dp low prev uz pc⟩

#print axioms basis_adjacent_upper
#print axioms basis_adjacent_lower
#print axioms basis_adjacent_triple
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
