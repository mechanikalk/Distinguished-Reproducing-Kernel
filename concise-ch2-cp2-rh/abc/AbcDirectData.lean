import AbcDirectStep
import AbcDirectRepeat
import AbcDirectScale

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

variable {U V W R S : X}

/-- Keep the powered sum and the original sum together. -/
def AbcDirectData (Q : X → X → Prop) (e o a b c d x y z m s q U : X) : Prop :=
  AbcDirectStep Q e o a b c d x y z U ∧ AbcPoint Q e o x y z m s ∧
    rc_count Q e o q ∧ am_mul Q e o b q y

theorem abc_direct_data (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ x y z m s q U, AbcDirectData Q e o a b c d x y z m s q U := by
  obtain ⟨x,y,z,m,s,ax,cz,out,⟨q,hq,bq⟩,_⟩ := abc_fold_power w base hd nd
  obtain ⟨_,A,_,_,ab,_⟩ := abc_repeat_legs w base
  obtain ⟨_,B,_,_,cy,_⟩ := abc_repeat_legs w out
  obtain ⟨U,_,hU,_,AU,_⟩ := abc_direct_repeat w base out nd ax cz hq bq ab cy
  exact ⟨x,y,z,m,s,q,U,⟨ax,cz,out.2.2.2.2.2.1,hU,A,B,ab,cy,AU⟩,out,hq,bq⟩

theorem abc_direct_equal (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (nd : ¬ SameRow Q d o)
    (data : AbcDirectData Q e o a b c d x y z m s q U) :
    (¬ SameRow Q U o) ∧ ∃ R, am_mul Q e o r q R ∧ am_mul Q e o s U R := by
  obtain ⟨⟨ax,cz,_,_,_,_,ab,cy,AU⟩,out,hq,bq⟩ := data
  obtain ⟨W,R,_,nW,AW,rq,sW⟩ := abc_direct_repeat w base out nd ax cz hq bq ab cy
  obtain ⟨_,_,_,mul⟩ := ab
  have eq := (am_cancel w (fun ao => base.2.2.2.1 ((am_zero w mul).mpr (.inr ao))) AW AU).mpr am_refl
  exact ⟨fun Uo => nW (am_trans eq Uo),R,rq,am_move w sW am_refl eq am_refl⟩

theorem abc_direct_compare (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (nd : ¬ SameRow Q d o)
    (data : AbcDirectData Q e o a b c d x y z m s q U)
    (cU : am_mul Q e o c U V) (sV : am_mul Q e o s V W)
    (rz : am_mul Q e o r z R) (dR : am_mul Q e o d R S) :
    Within Q e o R W ∧ Within Q e o W S := by
  obtain ⟨_,_,rq,sU⟩ := abc_direct_equal w base nd data
  obtain ⟨⟨ax,cz,_⟩,out,hq,bq⟩ := data
  exact abc_direct_scale w base out (rpow_count ax) nd ax cz hq bq rq sU cU sV rz dR

theorem abc_direct_dvd (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (nd : ¬ SameRow Q d o)
    (data : AbcDirectData Q e o a b c d x y z m s q U) :
    CountDvd Q e o U q := by
  obtain ⟨_,_,rq,sU⟩ := abc_direct_equal w base nd data
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w base
  obtain ⟨⟨ax,cz,_,hU,_⟩,out,hq,bq⟩ := data
  obtain ⟨_,ab,tc⟩ := base.2.2.2.2.2.2.1
  obtain ⟨_,xy,vz⟩ := out.2.2.2.2.2.2.1
  have nm := abc_dvd_product w (abc_dvd_product w (abc_fold_divides w base.1 nd ax)
    (show CountDvd Q e o b y from ⟨q,hq,bq⟩) ab xy) (abc_fold_divides w hc nd cz) tc vz
  obtain ⟨g,hg,rg⟩ := abc_divisor_radical w nm base.2.2.2.2.2.2.2 out.2.2.2.2.2.2.2
  obtain ⟨u,hu,gu⟩ := cd_mul w hg hU
  obtain ⟨v,_,ru⟩ := cd_mul w hr hu
  have uv := (am_cancel w nr ru rq).mpr (am_congr w (am_compose w rg gu ru) sU am_refl am_refl)
  exact ⟨g,hg,am_move w (aq_comm w gu (cd_axis w hU)) am_refl am_refl uv⟩

#print axioms AbcDirectData
#print axioms abc_direct_data
#print axioms abc_direct_equal
#print axioms abc_direct_compare
#print axioms abc_direct_dvd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
