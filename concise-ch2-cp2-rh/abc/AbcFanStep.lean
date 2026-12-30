import AbcFanRun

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

variable {F K : X}

/-- The two powered lower endpoints occupy opposite lifts. The
    first starts exactly at u. The second can start later, still
    below the same upper endpoint v. -/
theorem abc_fan_join (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (ll : IntrinsicSum Q l l h)
    (hu : rc_count Q e o u) (hq : rc_count Q e o q) (oq : ¬ CountDvd Q e o d q)
    (lq : am_mul Q e o l q g) (ug : IntrinsicSum Q u g z)
    (left : AbcFanCover Q e o d j h m u v) (right : AbcFanCover Q e o d j h m z v) :
    AbcFanCover Q e o d j l m u v := by
  refine ⟨left.1,?_⟩
  intro y uy
  rcases abc_fan_split w two hl nl ll hu hq oq lq ug uy with hit|hit
  · exact left.2 y hit
  obtain ⟨x,mark,zx,xv,xy⟩ := right.2 y hit
  exact ⟨x,mark,within_trans w ⟨g,count_mul w hl hq lq,ug⟩ zx,xv,xy⟩

/-- Read the very same two squarings in the selection and at
    the two moduli. An inner step contributes b to the odd
    quotient, an outer step contributes c. -/
theorem abc_fan_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d F)
    (kl : IntrinsicSum Q k e h) (hk : IntrinsicSum Q h k K)
    (dt : rpow_at Q e o d t q) (hp : rc_count Q e o p) (dp : am_mul Q e o d p q)
    (prev : AbcFanRun Q e o d F p K j) : AbcFanRun Q e o d F q k j := by
  intro a b c r s z l m u v hit _ hr nr fr hs os rs hz room qr ql cq zq
  have pd := abc_leg_two_prime w two
  have hF := count_mul w pd.1 pd.1 four
  have hq := count_mul w pd.1 hp dp
  have nq := abc_power_live w pd.1 pd.2.1 dt
  have hl := count_mul w hq hr qr
  have nl := aq_live w qr nq nr
  have pp := (ri_double w two).mp dp
  obtain ⟨R,hR,Fr⟩ := cd_mul w hF hr
  have nR := aq_live w Fr (aq_live w four pd.2.1 pd.2.1) nr
  have fR : CountDvd Q e o F R := ⟨r,hr,Fr⟩
  obtain ⟨L,ll⟩ := (an_group w).reversible.toProbeSum.total l l
  obtain ⟨pR,pL⟩ := abc_fan_scale w two four hp dp qr ql Fr ll
  obtain ⟨⟨A,B,C,i,i',cc,ab,di,di',inside⟩,⟨U,V,W,y,x,x',ay,yy,_,_,ac,dx,dx',_,outside⟩⟩ :=
    abc_first_branch w two kl hk hit
  obtain ⟨even,_,_,point,_⟩ := hit
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  have ha := point.1
  have hb := point.2.1
  have ob := (abc_one_odd w point two).resolve_right (fun no => no even)
  have oc : ¬ CountDvd Q e o d c := fun dc => ob (cd_diff w pd.1 hb even dc point.2.2.2.2.2.1)
  have cz := abc_first_room_le w hc room
  have nz : ¬ SameRow Q z o := fun zo => read_no_back w
    (show Smaller Q e o z c from ⟨c,hc,nc,an_swap w ((rc_add_zero w zo).mpr am_refl)⟩) cz
  obtain ⟨Z,hZ,zz⟩ := cd_mul w hz hz
  have Zv := abc_first_double w hz nz hp pp zz zq
  have Cu := abc_first_double w hc nc hp pp cc cq
  have roomC := abc_first_room w (rc_null (show SameRow Q o o from am_refl)) hc
    ⟨c,hc,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩ hz room
    (an_swap w ((rc_add_zero w am_refl).mpr am_refl)) cc zz
  obtain ⟨S,hS,oS,RS⟩ := abc_fan_factor w two four hs os rs Fr hb ob ab di di'
  have left := prev A B C R S Z L m u v inside ⟨c,hc,cc⟩ hR nR fR hS oS RS hZ roomC pR pL Cu Zv
  have hy := count_add w ha hc ay
  have ny := abc_add_live w hc ha nc (an_swap w ay)
  obtain ⟨Y,yq,_⟩ := abc_power w hy ny hq
  have WY := abc_first_double w hy ny hp pp yy yq
  have roomW := abc_first_room w ha hc ⟨b,hb,point.2.2.2.2.2.1⟩ hz room ay yy zz
  obtain ⟨T,hT,oT,RT⟩ := abc_fan_factor w two four hs os rs Fr hc oc ac dx dx'
  have right := prev U V W R T Z L m Y v outside ⟨y,hy,yy⟩ hR nR fR hT oT RT hZ roomW pR pL WY Zv
  obtain ⟨b',g',hb',ob',lb,ug⟩ :=
    abc_fan_lift w two four hr fr hc oc hs os rs (an_swap w ay) dt qr cq yq
  exact abc_fan_join w two hl nl ll (abc_power_count w hc cq) hb' ob' lb ug left right

#print axioms abc_fan_join
#print axioms abc_fan_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
