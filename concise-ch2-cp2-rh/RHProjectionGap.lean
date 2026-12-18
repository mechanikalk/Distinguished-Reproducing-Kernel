import RHOrthogonal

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
variable {A B C E F G H I J S T U V W Y Z : X}


variable {sign : Bool}

/-- The second pole lies on the first polar. Removing the first component
    leaves the mixed reading against the second pole unchanged. -/
theorem drop_mixed (w : rw_marked Q e o f M D P)
    (drop : hs_drop Q e o sign a x b y k c u d v)
    (inc : hs_pair Q e o sign g z b y o) (xz : hs_pair Q e o sign a x g z m) :
    hs_pair Q e o sign d v g z m := by
  obtain ⟨kb,ky,cd,uv,vy⟩ := drop
  have cz := hs_first w (hs_swap w inc am_star_zero) kb ky (am_zero_right w (ad_axis w kb))
  obtain ⟨_,vz⟩ := hs_total w sign (hs_args w vy).1 (hs_args w inc).1 v z
  have same := hs_unique w (hs_add w cz vz cd uv
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) _).1) xz
  obtain ⟨i,p,r,s,ai,bi,yz,rs,sum⟩ := vz
  exact ⟨i,p,r,s,ai,bi,yz,rs,(ag_rows w am_refl am_refl same).mp sum⟩

/-- Project the residual V onto the polar of Z. Its new residual H
    satisfies h(V,V) = eta(X,Z) h(X,X) + h(H,H), for either sign.
    No normalization by the norm of V occurs. -/
theorem drop_second (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o sign a x a x i)
    (drop : hs_drop Q e o sign a x b y k c u d v)
    (vv : hs_pair Q e o sign d v d v l)
    (inc : hs_pair Q e o sign g z b y o) (xz : hs_read Q e o sign a x g z s r) :
    ∃ A B C E F G H, hs_drop Q e o sign d v g z A B C E F ∧
      hs_pair Q e o sign E F E F H ∧ am_mul Q e o r i G ∧ IntrinsicSum Q G H l := by
  obtain ⟨_,j,m,n,h,p,xx',zz,xm,zn,ij',mn,nh,div,_⟩ := xz
  have ij := am_move w ij' (hs_unique w xx' xx) am_refl am_refl
  have nj : ¬ SameRow Q j o := fun eq => nh ((am_zero w ij).mpr (.inr eq))
  have vz := drop_mixed w drop inc xm
  have zv := hs_swap w vz (hs_adjoint w xm zn)
  obtain ⟨A,B,C,E,F,part⟩ := hs_drop_total w (hs_args w vv).1 v zz nj
  obtain ⟨G,H,_,_,_,hh,_,_,gh,jg,_⟩ := hs_decompose w vv zz nj vz zv mn part
  have rj := hs_axis w zz
  have rp := (hs_div_exact w (am_closed w ij rj) nh).mp div
  obtain ⟨_,ri,_⟩ := am_total w (ad_axis w rp) i
  have jr := aq_comm w (am_compose w ri ij rp) rj
  exact ⟨A,B,C,E,F,G,H,part,hh,
    am_move w ri am_refl am_refl ((am_cancel w nj jr jg).mpr am_refl),gh⟩

/-- Convert the orthogonal norm sum into the gap in the two readings. -/
theorem drop_difference (w : rw_marked Q e o f M D P)
    (ri : Aligned Q e i) (ni : ¬ SameRow Q i o)
    (tp : hs_div Q e o p i t) (pl : IntrinsicSum Q p l i)
    (rj : am_mul Q e o r i j) (jh : IntrinsicSum Q j h l)
    (sr : IntrinsicSum Q s r e) (gd : hs_div Q e o h i g) :
    IntrinsicSum Q t g s := by
  have group := an_group w
  have ti := (hs_div_exact w ri ni).mp tp
  have gi := (hs_div_exact w ri ni).mp gd
  obtain ⟨m,rm,tg,_⟩ := ah_sum w (ad_axis w ti) (ad_axis w gi)
  obtain ⟨n,mi,_⟩ := am_total w rm i
  have ph := ad_right w group tg ti gi mi
  obtain ⟨_,nj⟩ := group.reversible.toProbeSum.total n j
  have jn := an_swap w ((ag_rows w am_refl am_refl
    (group.single (az_rotate w ph (an_swap w jh) nj) pl)).mp nj)
  have rs := az_diff_axis w (ad_axis w rj) am_unit (an_swap w sr)
  obtain ⟨_,si,_⟩ := am_total w rs i
  have eq := group.cancel jn (ad_right w group (an_swap w sr) rj si am_one_left) am_refl
  have ms := (am_cancel w ni (aq_comm w mi ri) (aq_comm w si ri)).mpr eq
  exact (ag_rows w am_refl am_refl ms).mp tg

/-- A zero residual is equivalent to membership of the line spanned
    by the pole. The zero input is allowed. -/
theorem drop_zero_iff (w : rw_marked Q e o f M D P)
    (yy : hs_pair Q e o sign b y b y j) (nj : ¬ SameRow Q j o)
    (drop : hs_drop Q e o sign a x b y k c u d v) :
    SameRow Q d o ∧ SameRow Q v o ↔ ∃ h, hs_smul Q e o h (b,y) (a,x) := by
  have kb := drop.1
  have ky := drop.2.1
  have cd := drop.2.2.1
  have uv := drop.2.2.2.1
  constructor
  · rintro ⟨do',vo⟩
    exact ⟨k,am_move w kb am_refl am_refl ((rc_add_zero w do').mp cd),
      am_move w ky am_refl am_refl ((rc_add_zero w vo).mp uv)⟩
  rintro ⟨m,mb,my⟩
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have part : hs_drop Q e o sign a x b y m a x o o :=
    ⟨mb,my,(zero a).2,(zero x).2,hs_first w yy am_zero_left am_zero_left am_zero_left⟩
  exact (hs_drop_unique w (am_closed w mb (hs_args w yy).1) yy nj drop part).2.2.2

theorem compact_square (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o true a x a x i) : ro_real_square Q e o i := by
  obtain ⟨_,_,_,_,ai,prod,xs,vt,sum⟩ := xx
  exact ro_add w (rr_norm w ai prod) (ro_transport w (ro_diag w xs) vt) sum

/-- The signed difference is a square on the compact face. Equality
    means that the first residual is a scalar multiple of Z. -/
theorem compact_drop_gap (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (xx : hs_pair Q e o true a x a x i) (ni : ¬ SameRow Q i o)
    (drop : hs_drop Q e o true a x b y k c u d v)
    (vv : hs_pair Q e o true d v d v l)
    (tp : hs_div Q e o p i t) (pl : IntrinsicSum Q p l i)
    (inc : hs_pair Q e o true g z b y o) (xz : hs_read Q e o true a x g z s r) :
    (∃ h, IntrinsicSum Q t h s ∧ ro_real_square Q e o h) ∧
    (s = t ↔ ∃ m, hs_smul Q e o m (g,z) (d,v)) := by
  obtain ⟨_,_,_,E,F,_,H,part,hh,rj,jh⟩ := drop_second w xx drop vv inc xz
  have ri := hs_axis w xx
  obtain ⟨h,gd,_⟩ := hs_div_total w (hs_axis w hh) ri
  have sum := drop_difference w ri ni tp pl rj jh (hs_laws w xz).1 gd
  have sq := ro_quot w (compact_square w xx) (compact_square w hh) ni
    ((hs_div_exact w ri ni).mp gd)
  obtain ⟨_,j,_,_,_,_,_,zz,_,_,ij,_,nr,_⟩ := xz
  have nz : ¬ SameRow Q j o := fun eq => nr ((am_zero w ij).mpr (.inr eq))
  have mult := drop_zero_iff w zz nz part
  have test := (hs_zero w hh).trans ((hs_anisotropic w).trans mult)
  refine ⟨⟨h,sum,sq⟩,?_,?_⟩
  · intro eq
    have ho := (an_group w).cancel sum
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).2
      (by rw [eq]; exact am_refl)
    exact test.mp (((hs_div_zero w gd).mp ho).resolve_right ni)
  intro prop
  have ho := (hs_div_zero w gd).mpr (.inl (test.mpr prop))
  exact pin (rw_exact pin (ad_axis w ((hs_div_exact w ri ni).mp tp)))
    (am_rev ((rc_add_zero w ho).mp sum))

#print axioms drop_mixed
#print axioms drop_second
#print axioms drop_difference
#print axioms drop_zero_iff
#print axioms compact_square
#print axioms compact_drop_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
