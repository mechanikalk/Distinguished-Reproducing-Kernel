import AbcMirrorForm
import AbcMirrorSupport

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

variable {K C H W : X}

/-- Symmetric placement of the two original summands. The first
    leg of the primitive square is a multiple of the original
    height c. The other leg has the support of the summands. -/
def AbcMirrorImage (Q : X → X → Prop) (e o a b c r K s : X) : Prop :=
  AbcTriHeight Q e o K s ∧
  ∃ z h u H W C T F, rc_count Q e o z ∧ rc_count Q e o h ∧
    am_mul Q e o c h u ∧ Smaller Q e o u z ∧ am_mul Q e o z z K ∧
    am_mul Q e o r h H ∧ am_mul Q e o H z W ∧ AbcRadical Q e o W s ∧
    am_mul Q e o c c C ∧ Within Q e o z C ∧
    IntrinsicSum Q z z T ∧ IntrinsicSum Q T T F ∧ Within Q e o C F ∧
    ∃ v i j m, AbcPoint Q e o i j K m s ∧ AbcLegs Q e o i j K u v z ∧ AbcMirrorForm Q e o a b u v

/-- The larger parameter y satisfies c ≤ 2y and y² ≤ z.
    Thus c² ≤ 4z, using the same z as in the support calculation. -/
theorem abc_mirror_image (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (tri : AbcTriHeight Q e o K s) (out : AbcPoint Q e o i j K m s)
    (legs : AbcLegs Q e o i j K u v z)
    (form : AbcMirrorForm Q e o a b u v)
    (hh : rc_count Q e o h) (ch : am_mul Q e o c h u)
    (pass : ∀ p, CountPrime Q e o p →
      (CountDvd Q e o p v ↔ CountDvd Q e o p a ∨ CountDvd Q e o p b))
    (cc : am_mul Q e o c c C) (uz : Smaller Q e o u z) (zC : Within Q e o z C)
    (low : ∃ y, rc_count Q e o y ∧ (∃ Y, am_mul Q e o y y Y ∧ Within Q e o Y z) ∧
      ∃ D', IntrinsicSum Q y y D' ∧ Within Q e o c D') :
    AbcMirrorImage Q e o a b c r K s := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨hc,_,_,_,hr,_⟩ := abc_positive w point
  have hz := legs.2.2.1
  obtain ⟨H,hH,rh⟩ := cd_mul w hr hh
  obtain ⟨W,_,Hz⟩ := cd_mul w hH hz
  have rad := abc_mirror_radical w point out legs hh ch pass rh Hz
  obtain ⟨y,hy,⟨Y,yy,Yz⟩,D',dbl,cD⟩ := low
  obtain ⟨d,two⟩ := plus e e
  have hd := rc_succ (count_one w) two
  obtain ⟨q,hq,dd⟩ := cd_mul w hd hd
  have hD := count_add w hy hy dbl
  obtain ⟨A,_,DD⟩ := cd_mul w hD hD
  have dy := (ri_double w two).mpr dbl
  have qY := aq_quad w dy dy dd yy DD
  obtain ⟨T,twice⟩ := plus z z
  obtain ⟨F,four⟩ := plus T T
  have qz := am_compose w dd ((ri_double w two).mpr twice) ((ri_double w two).mpr four)
  have CF := within_trans w (abc_mul_mono w hc hD cD cD cc DD)
    (abc_mul_mono w hq hz (abc_within_self w q) Yz qY qz)
  exact ⟨tri,z,h,u,H,W,C,T,F,hz,hh,ch,uz,legs.2.2.2.2.2,rh,Hz,rad,cc,zC,twice,four,CF,
    v,i,j,m,out,legs,form⟩

/-- The strict gap on the first leg gives an increase of the ratio
    of height to radical, even if the fresh factors are squarefree. -/
theorem abc_mirror_gain (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (image : AbcMirrorImage Q e o a b c r K s)
    (cs : am_mul Q e o c s x) (rK : am_mul Q e o r K y) : Smaller Q e o x y := by
  obtain ⟨tri,z,h,u,H,W,_,_,_,hz,hh,ch,uz,zz,rh,Hz,rad,_,_,_,_,_,_,_,_,_,out,legs,_⟩ := image
  obtain ⟨_,nK,hs,ns,_⟩ := abc_tri_data w tri
  have hH := count_mul w hr hh rh
  have hW := count_mul w hH hz Hz
  have sW := (rad.2 W hW).mpr (fun _ _ _ _ hit => hit)
  have nu : ¬ SameRow Q u o := fun uo => out.2.2.1 ((am_zero w legs.2.2.2.1).mpr (.inl uo))
  have nh : ¬ SameRow Q h o := fun ho => nu ((am_zero w ch).mpr (.inr ho))
  obtain ⟨b,hb,zr⟩ := cd_mul w hz hr
  have nz : ¬ SameRow Q z o := fun zo => nK ((am_zero w zz).mpr (.inl zo))
  have nW := aq_live w Hz (aq_live w rh nr nh) nz
  obtain ⟨g,_,cW⟩ := cd_mul w hc hW
  have bh := am_compose w zr rh (aq_comm w Hz (cd_axis w hz))
  have ub := am_compose w ch (aq_comm w bh (cd_axis w hh)) cW
  have bz := am_compose w (aq_comm w zr (cd_axis w hr)) zz rK
  have gy := (abc_dilate w (count_mul w hc hh ch) hz hb (aq_live w zr nz nr)
    (aq_comm w ub (cd_axis w hb)) bz).mp uz
  exact abc_smooth_above w (count_mul w hc hs cs) (count_mul w hr (count_mul w hz hz zz) rK)
    (abc_mul_mono w hc hW (abc_within_self w c) (divisor_within w hs nW sW) cs cW) gy

#print axioms AbcMirrorImage
#print axioms abc_mirror_image
#print axioms abc_mirror_gain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
