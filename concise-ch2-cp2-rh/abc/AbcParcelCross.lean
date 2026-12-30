import AbcSmoothLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c i j k m n r s x y z W U V : X}

/-- The factor x of a leaves a complementary count at most W. -/
def AbcParcelFactor (Q : X → X → Prop) (e o W x a : X) : Prop :=
  rc_count Q e o x ∧ ∃ v, rc_count Q e o v ∧ Within Q e o v W ∧ am_mul Q e o x v a

theorem abc_parcel_factor_move (w : rw_marked Q e o f M D P)
    (xa : AbcParcelFactor Q e o W x a) (xy : SameRow Q x y) :
    AbcParcelFactor Q e o W y a := by
  obtain ⟨hx,v,hv,vW,xv⟩ := xa
  exact ⟨count_move w hx xy,v,hv,vW,am_move w xv xy am_refl am_refl⟩

/-- The lower height W³ and the complementary factor of c force W² ≤ z.
    Each cross product is then at most xyz. Their common gap must vanish. -/
theorem abc_parcel_cross (w : rw_marked Q e o f M D P)
    (left : AbcPoint Q e o a b c n r) (right : AbcPoint Q e o i j k m s)
    (hW : rc_count Q e o W) (WW : am_mul Q e o W W U)
    (UW : am_mul Q e o U W V) (vc : Within Q e o V c)
    (xa : AbcParcelFactor Q e o W x a) (yb : AbcParcelFactor Q e o W y b)
    (zc : AbcParcelFactor Q e o W z c) (xi : AbcParcelFactor Q e o W x i)
    (yj : AbcParcelFactor Q e o W y j) (zk : AbcParcelFactor Q e o W z k) :
    SameRow Q a i ∧ SameRow Q b j ∧ SameRow Q c k := by
  obtain ⟨hz,C,hC,CW,zC⟩ := zc
  have hU := count_mul w hW hW WW
  have Uz : Within Q e o U z := by
    have nC : ¬ SameRow Q C o := fun co =>
      (abc_positive w left).2.1 ((am_zero w zC).mpr (.inr co))
    obtain ⟨t,_,CU⟩ := cd_mul w hC hU
    have tv := abc_mul_mono w hU hW (abc_within_self w U) CW
      (aq_comm w CU (cd_axis w hU)) UW
    exact (abc_order w hU hz).resolve_right fun zU =>
      read_no_back w ((abc_dilate w hz hU hC nC (aq_comm w zC (cd_axis w hC)) CU).mp zU)
        (within_trans w tv vc)
  obtain ⟨hx,A,hA,AW,xA⟩ := xa
  obtain ⟨hy,B,hB,BW,yB⟩ := yb
  obtain ⟨_,I,hI,IW,xI⟩ := xi
  obtain ⟨_,J,hJ,JW,yJ⟩ := yj
  obtain ⟨_,K,hK,_,zK⟩ := zk
  obtain ⟨p,hp,xy⟩ := cd_mul w hx hy
  obtain ⟨q,_,pz⟩ := cd_mul w hp hz
  obtain ⟨u,_,aj⟩ := cd_mul w left.1 right.2.1
  obtain ⟨v,_,ib⟩ := cd_mul w right.1 left.2.1
  obtain ⟨d,_,AJ⟩ := cd_mul w hA hJ
  obtain ⟨g,_,IB⟩ := cd_mul w hI hB
  have dz := within_trans w (abc_mul_mono w hA hW AW JW AJ WW) Uz
  have gz := within_trans w (abc_mul_mono w hI hW IW BW IB WW) Uz
  exact abc_slope_cross_bound w left right hx hy hz
    ⟨A,hA,xA⟩ ⟨B,hB,yB⟩ ⟨C,hC,zC⟩ ⟨I,hI,xI⟩ ⟨J,hJ,yJ⟩ ⟨K,hK,zK⟩
    xy pz aj (aq_comm w ib (cd_axis w left.2.1))
    (abc_mul_mono w hp hz (abc_within_self w p) dz (aq_quad w xA yJ xy AJ aj) pz)
    (abc_mul_mono w hp hz (abc_within_self w p) gz (aq_quad w xI yB xy IB ib) pz)

#print axioms AbcParcelFactor
#print axioms abc_parcel_factor_move
#print axioms abc_parcel_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
