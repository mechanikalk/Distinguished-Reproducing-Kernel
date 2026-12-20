import AbcSlopeCross
import AbcSlopeDigits
import AbcSlopeList
import AbcSlopeQuotient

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

variable {A B I U V : X}

/-- Three common divisors, with the product of the two summands
    tested at scale B. No height ceiling enters this class. -/
def AbcSlopeBand (Q : X → X → Prop) (e o B x y z q a b c : X) : Prop :=
  ∃ n r t v, AbcPoint Q e o a b c n r ∧
    CountDvd Q e o x a ∧ CountDvd Q e o y b ∧ CountDvd Q e o z c ∧
    am_mul Q e o a b t ∧ am_mul Q e o B t v ∧ Within Q e o v q

/-- The quotient of the first summand by its specified divisor
    gives the position read in base B. -/
def AbcSlopeDigit (Q : X → X → Prop) (e o B x a l : X) : Prop :=
  ∃ A, rc_count Q e o A ∧ am_mul Q e o x A a ∧ AbcDigits Q e o B A l

theorem abc_slope_cross_cap (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (ha : rc_count Q e o a) (hi : rc_count Q e o i) (hj : rc_count Q e o j)
    (first : AbcSlopeDigit Q e o B x a l) (second : AbcSlopeDigit Q e o B x i t)
    (same : SameRow Q l t) (ij : am_mul Q e o i j u) (Bu : am_mul Q e o B u v)
    (vq : Within Q e o v q) (aj : am_mul Q e o a j g) : Within Q e o g q := by
  obtain ⟨A,hA,xA,dA⟩ := first
  obtain ⟨I,hI,xI,dI⟩ := second
  obtain ⟨U,hU,BI⟩ := cd_mul w hB hI
  obtain ⟨V,_,Bi⟩ := cd_mul w hB hi
  have AU := abc_slope_digits w hB eB hA hI dA dI same BI
  have Ux := am_compose w BI (aq_comm w xI (cd_axis w hI)) Bi
  have aV := abc_mul_mono w hx hU (abc_within_self w x) AU xA (aq_comm w Ux (cd_axis w hx))
  exact within_trans w (abc_mul_mono w ha hj aV (abc_within_self w j) aj
    (am_compose w Bi ij Bu)) vq

/-- A single leading position for a/x recovers the entire sum.
    Both cross products must be at most xyz. -/
theorem abc_slope_band_decode (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (xy : am_mul Q e o x y p) (pz : am_mul Q e o p z q)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (left : AbcSlopeBand Q e o B x y z q a b c)
    (right : AbcSlopeBand Q e o B x y z q i j k)
    (first : AbcSlopeDigit Q e o B x a l) (second : AbcSlopeDigit Q e o B x i t)
    (same : SameRow Q l t) : SameRow Q a i ∧ SameRow Q b j ∧ SameRow Q c k := by
  obtain ⟨_,_,_,_,one,xa,yb,zc,ab,Bu,uq⟩ := left
  obtain ⟨_,_,_,_,two,xi,yj,zk,ij,Bv,vq⟩ := right
  obtain ⟨g,_,aj⟩ := cd_mul w one.1 two.2.1
  obtain ⟨h,_,ib⟩ := cd_mul w two.1 one.2.1
  exact abc_slope_cross_bound w one two hx hy hz xa yb zc xi yj zk xy pz aj
    (aq_comm w ib (cd_axis w one.2.1))
    (abc_slope_cross_cap w hx hB eB one.1 two.1 two.2.1 first second same ij Bv vq aj)
    (abc_slope_cross_cap w hx hB eB two.1 one.1 one.2.1 second first (am_rev same) ab Bu uq ib)

/-- The leading position of z bounds the number of ordered sums,
    even when the size of their individual terms is unrestricted. -/
theorem abc_slope_band (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (xy : am_mul Q e o x y p) (pz : am_mul Q e o p z q)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (digits : AbcDigits Q e o B z d) :
    AbcAtMost Q e o d (AbcSlopeBand Q e o B x y z q) := by
  refine abc_slope_list w (R := fun a _ _ l => AbcSlopeDigit Q e o B x a l)
    (abc_digits_range w hB eB digits).1 ?_ ?_
  · rintro a b c ⟨_,_,_,_,point,xa,yb,_,ab,Bt,vq⟩
    obtain ⟨A,U,hA,nA,xA,BA,Uz⟩ :=
      abc_slope_quotient w point hx hy hz xa yb xy pz hB ab Bt vq
    obtain ⟨l,hl,ld,dA⟩ := abc_slope_digit_bound w hB eB hA nA BA Uz digits
    exact ⟨l,hl,ld,A,hA,xA,dA⟩
  intro a b c i j k l t left right _ first second same
  exact abc_slope_band_decode w hx hy hz xy pz hB eB left right first second same

#print axioms AbcSlopeBand
#print axioms AbcSlopeDigit
#print axioms abc_slope_cross_cap
#print axioms abc_slope_band_decode
#print axioms abc_slope_band
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
