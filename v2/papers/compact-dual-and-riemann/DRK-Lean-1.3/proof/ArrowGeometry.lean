import Selection

/-! Inner products, compact and partner cell laws, curvature and response. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

theorem hs_div_unique (w : rw_marked Q e o f M D P)
    (h : hs_div Q e o a b t) (g : hs_div Q e o c d u)
    (ac : SameRow Q a c) (bd : SameRow Q b d) : SameRow Q t u := by
  obtain ⟨_,i,mul⟩ := h
  obtain ⟨_,j,prod⟩ := g
  exact am_congr w mul prod ac (ac_recip_unique w i j bd)

theorem hs_div_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ t, hs_div Q e o a b t ∧ Aligned Q e t := by
  obtain ⟨i,h⟩ := ac_recip_total w rb
  have ri : Aligned Q e i := by
    rcases h with ⟨_,z⟩|inv
    · exact am_along (am_null w) (am_rev z)
    exact ad_axis w (am_reverse w inv)
  obtain ⟨t,mul,_⟩ := am_total w ra i
  exact ⟨t,⟨i,h,mul⟩,am_closed w mul ri⟩

theorem hs_div_exact (w : rw_marked Q e o f M D P)
    (rb : Aligned Q e b) (nb : ¬ SameRow Q b o) :
    hs_div Q e o a b t ↔ am_mul Q e o t b a := by
  constructor
  · rintro ⟨i,h,mul⟩
    have bi := h.resolve_left (fun z => nb z.1)
    exact am_compose w mul (am_reverse w bi) (am_one_right w (ad_axis w mul))
  intro m
  obtain ⟨i,_,_,_,bi,_⟩ := am_inverse w rb nb
  exact ⟨i,.inr bi,am_compose w m bi (am_one_right w (ad_axis w m))⟩

theorem hs_partner_zero (w : rw_marked Q e o f M D P) :
    ac_partner Q e o x y o ↔ hs_pair Q e o false e x e y o := by
  refine Iff.trans (hs_partner w) ?_
  constructor
  · rintro ⟨_,_,h,p,inv⟩
    exact (hs_zero w h).mp ((hs_cube_zero w p).mp ((ac_recip_zero w inv).mp am_refl))
  exact fun h => ⟨o,o,h,⟨o,am_zero_left,am_zero_left⟩,.inl ⟨am_refl,am_refl⟩⟩

theorem hs_domain (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) (rb : Aligned Q e b) :
    (∃ q t, hs_read Q e o sign a x b y q t) ↔
    (¬ hs_pair Q e o sign a x a x o) ∧ (¬ hs_pair Q e o sign b y b y o) := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,xx,yy,_,_,ij,_,nr,_⟩
    exact ⟨fun zero => nr ((am_zero w ij).mpr (.inl (hs_unique w xx zero))),
      fun zero => nr ((am_zero w ij).mpr (.inr (hs_unique w yy zero)))⟩
  rintro ⟨nx,ny⟩
  obtain ⟨i,xx⟩ := hs_total w sign ra ra x x
  obtain ⟨j,yy⟩ := hs_total w sign rb rb y y
  obtain ⟨c,xy⟩ := hs_total w sign ra rb x y
  obtain ⟨d,yx⟩ := hs_total w sign rb ra y x
  obtain ⟨r,ij,_⟩ := am_total w (hs_axis w xx) j
  obtain ⟨s,cd,_⟩ := am_total w (hs_axis w xy) d
  have nr := aq_live w ij (fun h => nx ((hs_zero w xx).mp h)) (fun h => ny ((hs_zero w yy).mp h))
  obtain ⟨t,div,_⟩ := hs_div_total w (am_closed w cd (hs_axis w yx)) (am_closed w ij (hs_axis w yy))
  obtain ⟨q,sum⟩ := (an_group w).reversible.onto t e
  exact ⟨q,t,i,j,c,d,r,s,xx,yy,xy,yx,ij,cd,nr,div,an_swap w sum⟩

end

section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

theorem rball_factor (w : rw_marked Q e o f M D P) (st : ro_real_square Q e o t)
    (le : ro_less Q e o t e ∨ SameRow Q t e)
    (lt : ro_less Q e o a e) (m : am_mul Q e o t a b) : ro_less Q e o b e := by
  rcases ro_cases w t with tz|nt
  · exact ro_lt_rows w ((ro_pos_iff w).mp (ro_unit w))
      (am_rev ((am_zero w m).mpr (.inl tz))) am_refl
  have bt := (ro_dilate w ⟨st,nt⟩ m (am_one_right w (ad_axis w m))).mp lt
  exact le.elim (ro_trans w bt) (ro_lt_rows w bt am_refl)

/-- Cauchy-Schwarz puts the squared norm of every cross reading
    strictly below the unit, even when one input is the zero row. -/
theorem rball_cross (w : rw_marked Q e o f M D P)
    (hx : rball Q e o x) (hy : rball Q e o y)
    (xy : ap_value Q e o x y c) (yx : ap_value Q e o y x d)
    (cd : am_mul Q e o c d z) : ro_less Q e o z e := by
  obtain ⟨a,xx,ha⟩ := hx
  obtain ⟨b,yy,hb⟩ := hy
  obtain ⟨r,ab,_⟩ := am_total w xx.1 b
  have lt := rball_factor w (ro_diag w xx) (.inl ha) hb ab
  obtain ⟨⟨j,sq,sj⟩,_⟩ := rm_cauchy w xx yy xy yx ab cd
  rcases ro_cases w j with zero|live
  · exact ro_lt_rows w lt (am_rev ((rm_compare w sj sq).1.mpr zero)) am_refl
  exact ro_trans w ⟨j,⟨sq,live⟩,sj⟩ lt

theorem rball_avoid (w : rw_marked Q e o f M D P)
    (hx : rball Q e o x) (hy : rball Q e o y) : ¬ ap_value Q e o x y e :=
  fun xy => ro_strict w (rball_cross w hx hy xy (ap_swap w xy am_star_one) am_one_left) am_refl

/-- The zero used to extend the reciprocal table occurs exactly at
    the forbidden cross reading. This equivalence holds on all rows. -/
theorem rball_pole (w : rw_marked Q e o f M D P) (p : ac_partner Q e o x y z) :
    SameRow Q z o ↔ ap_value Q e o x y e := by
  obtain ⟨a,b,c,xy,ab,g,r⟩ := p
  apply Iff.trans (ac_recip_zero w r)
  apply Iff.trans (ac_shift_zero w g)
  exact ⟨fun eb => ap_compat w xy am_refl am_refl
    (an_unique w (an_swap w ab) (an_swap w eb)),
    fun h => (ag_rows w (ap_unique w xy h) am_refl am_refl).mp ab⟩

theorem rball_pole_iff (w : rw_marked Q e o f M D P) :
    ac_partner Q e o x y o ↔ ap_value Q e o x y e := by
  refine ⟨fun h => (rball_pole w h).mp am_refl,?_⟩
  intro xy
  obtain ⟨z,p,_⟩ := (ac_total w x y).2
  exact (ac_move w am_refl am_refl ((rball_pole w p).mpr xy)).2 p

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}

theorem hs_boundary (w : rw_marked Q e o f M D P) :
    hs_pair Q e o false e x e y o ↔ ap_value Q e o x y e :=
  (hs_partner_zero w).symm.trans (rball_pole_iff w)

end

section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
variable {n p q r s : X}

theorem ri_two_live (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e a) :
    ¬ SameRow Q a o :=
  fun r => an_not_two w ((ag_rows w am_refl am_refl r).mp ee)

theorem ri_half_unique (w : rw_marked Q e o f M D P)
    (xx : IntrinsicSum Q x x a) (yy : IntrinsicSum Q y y b) (ab : SameRow Q a b) :
    SameRow Q x y := by
  obtain ⟨_,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  exact (am_cancel w (ri_two_live w ee) ((ri_double w ee).mpr xx)
    ((ri_double w ee).mpr yy)).mpr ab

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- First coefficient of B(x + t u,y) applied to a fixed vector v.
    Differentiate the outside scalar and the tilted column separately. -/
def BackVariation (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v c : X) :=
  ∃ d p a b k, hs_pair Q e o sign e x e y d ∧ Tilt Q e o sign x y v p ∧
    SignedProbe Q e o sign y u a ∧ SignedProbe Q e o sign y v b ∧
    am_mul Q e o d b k ∧ FrameSum Q e o p u a k c

theorem variation_total (w : rw_marked Q e o f M D P) (sign : Bool) (x y u v : X) :
    ∃ c, BackVariation Q e o sign x y u v c := by
  obtain ⟨d,h⟩ := hs_total w sign am_unit am_unit x y
  obtain ⟨p,g⟩ := tilt_total w sign x y v
  obtain ⟨a,ua⟩ := signed_total w sign y u
  obtain ⟨b,vb⟩ := signed_total w sign y v
  obtain ⟨k,db,_⟩ := am_total w (hs_axis w h) b
  obtain ⟨c,t⟩ := frame_sum_total w (signed_axis w ua) (am_closed w db (signed_axis w vb)) p u
  exact ⟨c,d,p,a,b,k,h,g,ua,vb,db,t⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

theorem partner_complement (w : rw_marked Q e o f M D P)
    (xy : hs_pair Q e o false e x e y a) :
    ∃ z, ap_value Q e o x y z ∧ IntrinsicSum Q a z e := by
  obtain ⟨z,_,h,neg,add⟩ := (hs_affine w).mp xy
  exact ⟨z,h,ro_back w add (an_swap w neg)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

theorem divide_vector (w : rw_marked Q e o f M D P)
    (rd : Aligned Q e d) (nd : ¬ SameRow Q d o) (u : X) :
    ∃ z, am_mul Q e o d z u := by
  obtain ⟨a,ra,_,_,da,_⟩ := am_inverse w rd nd
  obtain ⟨z,au,_⟩ := am_total w ra u
  obtain ⟨_,dz,_⟩ := am_total w rd z
  exact ⟨z,am_move w dz am_refl am_refl (am_rev (am_assoc w da au am_one_left dz))⟩

/-- The signed evaluation of a tilted vector is multiplied by D. -/
theorem tilt_read (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (h : Tilt Q e o sign x y u v)
    (pu : SignedProbe Q e o sign y u a) (da : am_mul Q e o d a b) :
    SignedProbe Q e o sign y v b := by
  obtain ⟨_,z,pu',ax,uz⟩ := h
  have ax' := am_move w ax (signed_unique w pu' pu) am_refl am_refl
  obtain ⟨c,pc⟩ := signed_total w sign y x
  obtain ⟨l,ac,_⟩ := am_total w (signed_axis w pu) c
  have sum := ad_right w (an_group w) (signed_base w base pc)
    am_one_left (aq_comm w ac (signed_axis w pc)) da
  exact signed_sum w pu (signed_scale w pc ax' ac) uz sum

/-- Solve u + φ(u)x = v by first solving D a = φ(v). -/
theorem tilt_solve (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o) (v : X) :
    ∃ u, Tilt Q e o sign x y u v := by
  obtain ⟨b,pb⟩ := signed_total w sign y v
  obtain ⟨a,ad⟩ := ap_divide w (hs_axis w base) (signed_axis w pb) nd
  obtain ⟨z,ax,_⟩ := am_total w (ad_axis w ad) x
  obtain ⟨u,zu⟩ := (an_group w).reversible.onto z v
  obtain ⟨i,pi⟩ := signed_total w sign y u
  obtain ⟨c,pc⟩ := signed_total w sign y x
  obtain ⟨k,ac,_⟩ := am_total w (ad_axis w ad) c
  have ka := an_swap w (ag_distrib w (signed_base w base pc)
    (am_one_right w (ad_axis w ad)) ac ad)
  obtain ⟨l,ki⟩ := (an_group w).reversible.toProbeSum.total k i
  have ia := (an_group w).cancel ki ka
    (signed_unique w (signed_sum w (signed_scale w pc ax ac) pi zu ki) pb)
  exact ⟨u,i,z,pi,am_move w ax (am_rev ia) am_refl am_refl,an_swap w zu⟩

/-- The inverse graph is admitted exactly off the pole. -/
def ChartMetric (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v : X) :=
  ¬ hs_pair Q e o sign e x e y o ∧ ChartBack Q e o sign x y v u

theorem metric_solve (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o) (u : X) :
    ∃ v, ChartMetric Q e o sign x y u v := by
  obtain ⟨z,dz⟩ := divide_vector w (hs_axis w base) nd u
  obtain ⟨v,vz⟩ := tilt_solve w base nd z
  exact ⟨v,fun h => nd (hs_unique w base h),d,z,base,vz,dz⟩

/-- The determinant of the inverse is a genuine reciprocal. At a zero
    denominator neither side has a witness. -/
theorem metric_det (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (dc : hs_cube Q e o d c) :
    PlaneDet Q e o f (ChartMetric Q e o sign x y) m ↔ am_mul Q e o c m e := by
  have rc := (cube_input w dc).2
  constructor
  · rintro ⟨u,v,eu,fv,uv⟩
    obtain ⟨r,cm,_⟩ := am_total w rc m
    have out := back_area w base uv eu.2 fv.2 dc cm
    exact am_move w cm am_refl am_refl (wa_unique w out (wa_unit w))
  intro cm
  have nc := fun h => am_one_live w ((am_zero w cm).mpr (.inl h))
  have nd := fun z => nc ((hs_cube_zero w dc).mpr z)
  obtain ⟨u,eu⟩ := metric_solve w base nd e
  obtain ⟨v,fv⟩ := metric_solve w base nd f
  obtain ⟨r,uv⟩ := wa_total w u v
  obtain ⟨s,cr,_⟩ := am_total w rc r
  have ef := back_area w base uv eu.2 fv.2 dc cr
  exact ⟨u,v,eu,fv,wa_compat w uv am_refl am_refl
    ((am_cancel w nc cr cm).mpr (wa_unique w ef (wa_unit w)))⟩

/-- Let p = x / D. Then D times the response to u plus φ(u)p is u. -/
theorem metric_chart (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (dp : am_mul Q e o d p x)
    (h : ChartMetric Q e o sign x y u v) (pu : SignedProbe Q e o sign y u a)
    (dv : am_mul Q e o d v b) (at' : am_mul Q e o a p t) :
    IntrinsicSum Q b t u := by
  obtain ⟨_,_,z,base',tilt,dz'⟩ := h
  have dz := am_move w dz' (hs_unique w base' base) am_refl am_refl
  obtain ⟨i,k,pi,ix,vk⟩ := tilt
  have rd := hs_axis w base
  obtain ⟨j,di,_⟩ := am_total w rd i
  obtain ⟨l,dj,_⟩ := am_total w rd j
  have la := signed_unique w (signed_scale w (tilt_read w base ⟨i,k,pi,ix,vk⟩ pi di) dz dj) pu
  obtain ⟨s,dk,_⟩ := am_total w rd k
  have jx := am_compose w di ix dk
  have jp := am_move w at' (am_rev la) am_refl am_refl
  have st := am_assoc w (aq_comm w dj (am_closed w di (ad_axis w ix))) dp jp jx
  exact ag_distrib w vk dv (am_move w dk am_refl am_refl (am_rev st)) dz

/-- The mixed metric expression follows by pairing the response with
    an arbitrary second direction. The evaluation point y can differ from x. -/
theorem metric_tensor (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (h : ChartMetric Q e o sign x y u v)
    (pu : SignedProbe Q e o sign y u a)
    (uk : ap_value Q e o u k b) (xk : ap_value Q e o x k c) (vk : ap_value Q e o v k g)
    (dd : am_mul Q e o d d i) (ig : am_mul Q e o i g j)
    (ac : am_mul Q e o a c m) (db : am_mul Q e o d b n) : IntrinsicSum Q j m n := by
  have rd := hs_axis w base
  obtain ⟨p,dp⟩ := divide_vector w rd (fun z => h.1 ((hs_zero w base).mp z)) x
  obtain ⟨l,dv,_⟩ := am_total w rd v
  obtain ⟨t,at',_⟩ := am_total w (signed_axis w pu) p
  obtain ⟨s,dl,_⟩ := am_total w rd l
  obtain ⟨r,dt,_⟩ := am_total w rd t
  obtain ⟨z,du,_⟩ := am_total w rd u
  have sr := ag_distrib w (metric_chart w base dp h pu dv at') dl dt du
  have iv := am_compose w dd dv dl
  obtain ⟨_,da,_⟩ := am_total w rd a
  obtain ⟨_,ax,_⟩ := am_total w (signed_axis w pu) x
  have eq := am_assoc w (aq_comm w da (signed_axis w pu)) dp (am_compose w da at' dt) ax
  have xr := am_move w ax am_refl am_refl (am_rev eq)
  obtain ⟨_,jm⟩ := (an_group w).reversible.toProbeSum.total j m
  have zn := ap_unique w (ap_add w (ap_linear w vk iv ig) (ap_linear w xk xr ac) sr jm)
    (ap_linear w uk du db)
  exact (ag_rows w am_refl am_refl zn).mp jm

theorem metric_unique (w : rw_marked Q e o f M D P)
    (h : ChartMetric Q e o sign x y u v) (k : ChartMetric Q e o sign x y u z) :
    SameRow Q v z := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
  have nd := fun z => h.1 ((hs_zero w base).mp z)
  have rd := hs_axis w base
  obtain ⟨p,dp⟩ := divide_vector w rd nd x
  obtain ⟨a,pu⟩ := signed_total w sign y u
  obtain ⟨_,dv,_⟩ := am_total w rd v
  obtain ⟨_,dz,_⟩ := am_total w rd z
  obtain ⟨_,at',_⟩ := am_total w (signed_axis w pu) p
  exact (am_cancel w nd dv dz).mpr ((an_group w).cancel
    (an_swap w (metric_chart w base dp h pu dv at'))
    (an_swap w (metric_chart w base dp k pu dz at')) am_refl)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Multiply two comparisons whose losses vanish together.
    The new loss is a·k+h·d when b=a+h and d=c+k. -/
theorem product_loss (w : rw_marked Q e o f M D P)
    (na : ro_real_square Q e o a) (pd : ro_positive Q e o d)
    (ac : am_mul Q e o a c i) (bd : am_mul Q e o b d j)
    (ah : IntrinsicSum Q a h b) (ck : IntrinsicSum Q c k d)
    (nh : ro_real_square Q e o h) (nk : ro_real_square Q e o k)
    (eq : SameRow Q h o → SameRow Q k o) :
    ∃ g, IntrinsicSum Q i g j ∧ ro_real_square Q e o g ∧ (SameRow Q g o ↔ SameRow Q h o) := by
  obtain ⟨l,ak,_⟩ := am_total w (ad_axis w ac) k
  obtain ⟨m,hd,_⟩ := am_total w (am_star_axis w (ro_self w nh)) d
  obtain ⟨u,ad,_⟩ := am_total w (ad_axis w ac) d
  obtain ⟨g,lm⟩ := (an_group w).reversible.toProbeSum.total l m
  have nl := ro_product w na nk ak
  have nm := ro_product w nh pd.1 hd
  refine ⟨g,az_rotate w (ag_distrib w ck ac ak ad) lm (ad_right w (an_group w) ah ad hd bd),
    ro_add w nl nm lm,?_,?_⟩
  · intro z
    have mo := (ro_proper w nl nm ((ag_rows w am_refl am_refl z).mp lm)).2
    exact ((am_zero w hd).mp mo).resolve_right pd.2
  intro ho
  exact am_trans (am_rev ((rc_add_zero w ((am_zero w hd).mpr (.inl ho))).mp lm))
    ((am_zero w ak).mpr (.inr (eq ho)))

theorem cube_loss (w : rw_marked Q e o f M D P)
    (na : ro_real_square Q e o a) (pb : ro_positive Q e o b)
    (ar : hs_cube Q e o a r) (bs : hs_cube Q e o b s)
    (ah : IntrinsicSum Q a h b) (nh : ro_real_square Q e o h) :
    ∃ g, IntrinsicSum Q r g s ∧ ro_real_square Q e o g ∧ (SameRow Q g o ↔ SameRow Q h o) := by
  obtain ⟨c,aa,ac⟩ := ar
  obtain ⟨d,bb,bd⟩ := bs
  obtain ⟨k,ck,nk,eq⟩ := product_loss w na pb aa bb ah ah nh nh (fun z => z)
  exact product_loss w na (ro_times w pb pb bb) ac bd ah ck nh nk eq.mpr

theorem inverse_positive (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (ax : am_mul Q e o a x e) : ro_positive Q e o x :=
  ⟨ro_quot w pa.1 (ro_unit w).1 pa.2 (am_reverse w ax),
    fun z => am_one_live w ((am_zero w ax).mpr (.inr z))⟩

/-- Taking reciprocals reverses the comparison. The loss is multiplied
    by the product of the reciprocals, which is strictly positive. -/
theorem inverse_loss (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (ax : am_mul Q e o a x e) (by' : am_mul Q e o b y e)
    (ah : IntrinsicSum Q a h b) (nh : ro_real_square Q e o h) :
    ∃ g, IntrinsicSum Q y g x ∧ ro_real_square Q e o g ∧ (SameRow Q g o ↔ SameRow Q h o) := by
  have px := inverse_positive w pa ax
  have py := inverse_positive w (ro_rise w nh pa (an_swap w ah)) by'
  have rx := ad_axis w (am_reverse w ax)
  have ry := ad_axis w (am_reverse w by')
  obtain ⟨p,xy,_⟩ := am_total w rx y
  have pp := ro_times w px py xy
  have ay := am_compose w (aq_comm w xy ry) (am_reverse w ax) (am_one_right w ry)
  have bx := am_compose w xy (am_reverse w by') (am_one_right w rx)
  obtain ⟨g,ph,_⟩ := am_total w (ad_axis w ay) h
  exact ⟨g,ag_distrib w ah ay ph bx,ro_product w pp.1 nh ph,
    fun z => ((am_zero w ph).mp z).resolve_left pp.2,fun z => (am_zero w ph).mpr (.inr z)⟩

theorem cube_adjoint (w : rw_marked Q e o f M D P) (star : am_star Q e o a b)
    (ar : hs_cube Q e o a r) (bs : hs_cube Q e o b s) : am_star Q e o r s := by
  obtain ⟨_,aa,ac⟩ := ar
  obtain ⟨_,bb,bd⟩ := bs
  exact ac_star_product w star (ac_star_product w star star aa bb) ac bd

theorem inverse_adjoint (w : rw_marked Q e o f M D P) (star : am_star Q e o a b)
    (ax : am_mul Q e o a x e) (by' : am_mul Q e o b y e) : am_star Q e o x y := by
  obtain ⟨z,_,xz,_⟩ := am_star_total w (ad_axis w (am_reverse w ax))
  obtain ⟨u,bz,_⟩ := am_total w (ad_axis w by') z
  have eu := am_star_congr w am_star_one (ac_star_product w star xz ax bz) am_refl
  have nb := fun t => am_one_live w ((am_zero w by').mpr (.inl t))
  exact am_star_move w xz am_refl ((am_cancel w nb bz by').mpr (am_rev eu))

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

theorem signed_term (w : rw_marked Q e o f M D P) (h : hs_sign Q o sign a c)
    (ab : am_mul Q e o a b i) (cb : am_mul Q e o c b k) (rb : Aligned Q e b) :
    hs_sign Q o sign i k := hs_sign_scale w h (aq_comm w ab rb) (aq_comm w cb rb)

/-- Coefficient equations for (D + a t)(p + v t) = x + u t modulo t²,
    obtained by varying the first point. No inverse operator occurs here. -/
def FirstResponse (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v : X) :=
  ∃ d p a b s, hs_pair Q e o sign e x e y d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d p x ∧
    SignedProbe Q e o sign y u a ∧ am_mul Q e o d v b ∧ am_mul Q e o a p s ∧
    IntrinsicSum Q b s u

/-- C is the negative of the connection matrix in the convention
    G = B⁻¹, so C(u)v = (∂ᵤB)(Gv). -/
def ConnectionRead (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v c : X) :=
  ∃ p, FirstResponse Q e o sign x y v p ∧ BackVariation Q e o sign x y u p c

theorem response_iff (w : rw_marked Q e o f M D P) :
    FirstResponse Q e o sign x y u v ↔ ChartMetric Q e o sign x y u v := by
  constructor
  · rintro ⟨d,p,a,b,s,base,nd,dp,pa,dv,ap,bs⟩
    obtain ⟨z,h⟩ := metric_solve w base nd u
    obtain ⟨_,dz,_⟩ := am_total w (hs_axis w base) z
    have zv := (am_cancel w nd dz dv).mpr ((an_group w).cancel
      (an_swap w (metric_chart w base dp h pa dz ap)) (an_swap w bs) am_refl)
    obtain ⟨off,j,t,bj,⟨i,k,⟨l,read,sig⟩,ik,zk⟩,jt⟩ := h
    exact ⟨off,j,t,bj,⟨i,k,⟨l,ap_compat w read zv am_refl am_refl,sig⟩,ik,
      (ag_rows w zv am_refl am_refl).mp zk⟩,jt⟩
  intro h
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
  have nd := fun z => h.1 ((hs_zero w base).mp z)
  obtain ⟨p,dp⟩ := divide_vector w (hs_axis w base) nd x
  obtain ⟨a,pa⟩ := signed_total w sign y u
  obtain ⟨b,dv,_⟩ := am_total w (hs_axis w base) v
  obtain ⟨s,ap,_⟩ := am_total w (signed_axis w pa) p
  exact ⟨d,p,a,b,s,base,nd,dp,pa,dv,ap,metric_chart w base dp h pa dv ap⟩

theorem connection_total (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o) (u v : X) :
    ∃ c, ConnectionRead Q e o sign x y u v c := by
  obtain ⟨p,g⟩ := metric_solve w base nd v
  obtain ⟨c,k⟩ := variation_total w sign x y u p
  exact ⟨c,p,(response_iff w).mpr g,k⟩

/-- Evaluate D G u + (φ(u)/D) x = u against the new direction. -/
theorem response_probed (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o)
    (h : FirstResponse Q e o sign x y u p) (pu : SignedProbe Q e o sign y u a)
    (id' : am_mul Q e o i d a)
    (jp : SignedProbe Q e o sign j p b) (jx : SignedProbe Q e o sign j x c)
    (ju : SignedProbe Q e o sign j u t)
    (db : am_mul Q e o d b k) (ci : am_mul Q e o c i l) : IntrinsicSum Q k l t := by
  have rd := hs_axis w base
  obtain ⟨z,dz⟩ := divide_vector w rd nd x
  obtain ⟨_,dp,_⟩ := am_total w rd p
  obtain ⟨_,ix,_⟩ := am_total w (ad_axis w id') x
  have sum := metric_chart w base dz ((response_iff w).mp h) pu dp (am_compose w id' dz ix)
  obtain ⟨_,kl⟩ := (an_group w).reversible.toProbeSum.total k l
  have val := signed_sum w (signed_scale w jp dp db)
    (signed_scale w jx ix (aq_comm w ci (ad_axis w ix))) sum kl
  exact (ag_rows w am_refl am_refl (signed_unique w val ju)).mp kl

theorem response_det (w : rw_marked Q e o f M D P) :
    PlaneDet Q e o f (FirstResponse Q e o sign x y) m ↔
    PlaneDet Q e o f (ChartMetric Q e o sign x y) m := by
  constructor
  · rintro ⟨u,v,a,b,h⟩
    exact ⟨u,v,(response_iff w).mp a,(response_iff w).mp b,h⟩
  rintro ⟨u,v,a,b,h⟩
  exact ⟨u,v,(response_iff w).mpr a,(response_iff w).mpr b,h⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

theorem affine_multiple (w : rw_marked Q e o f M D P) :
    (∃ h, hs_smul Q e o h (e,y) (e,x)) ↔ SameRow Q x y := by
  constructor
  · rintro ⟨h,he,hy⟩
    have eh := am_congr w he (am_one_right w (ad_axis w he)) am_refl am_refl
    exact am_congr w hy am_one_left (am_rev eh) am_refl
  intro eq
  exact ⟨e,am_one_left,am_move w am_one_left am_refl am_refl (am_rev eq)⟩

/-- Conditions proved below on the four raw entries of a returned table.
    The comparison is a determinant of order two. -/
def CellBound (Q : X → X → Prop) (e o x y i j a b : X) :=
  ro_positive Q e o i ∧ ro_positive Q e o j ∧ am_star Q e o a b ∧
    (SameRow Q x y → SameRow Q a i) ∧
    ∃ r s g, am_mul Q e o i j r ∧ am_mul Q e o a b s ∧
      IntrinsicSum Q s g r ∧ ro_real_square Q e o g ∧ (SameRow Q g o ↔ SameRow Q x y)

theorem affine_cube_rows (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o sign e x e x m) (xy : hs_pair Q e o sign e x e y u)
    (mi : hs_cube Q e o m i) (ua : hs_cube Q e o u a) (same : SameRow Q x y) :
    SameRow Q a i := by
  have um := hs_unique w xy (hs_move w xx am_refl am_refl am_refl same)
  obtain ⟨_,mm,mp⟩ := mi
  obtain ⟨_,uu,up⟩ := ua
  exact am_congr w up mp um (am_congr w uu mm um um)

theorem partner_factor (w : rw_marked Q e o f M D P)
    (bx : rball Q e o x) (by' : rball Q e o y) (h : ac_partner Q e o x y a) :
    ∃ u p, hs_pair Q e o false e x e y u ∧ hs_cube Q e o u p ∧ am_mul Q e o p a e := by
  obtain ⟨u,p,xy,up,h⟩ := (hs_partner w).mp h
  rcases h with ⟨po,_⟩|pa
  · exact False.elim (rball_avoid w bx by'
      ((hs_boundary w).mp ((hs_zero w xy).mp ((hs_cube_zero w up).mp po))))
  exact ⟨u,p,xy,up,pa⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

theorem normal_direction (w : rw_marked Q e o f M D P) (x : X) :
    ∃ v a, ap_value Q e o v x o ∧ ap_value Q e o v v a ∧ ¬ SameRow Q a o := by
  rcases ro_cases w x with z|live
  · exact ⟨e,e,ap_compat w (ap_null w (ra_origin w) e) am_refl (am_rev z) am_refl,
      ap_scalar w am_unit,am_one_live w⟩
  obtain ⟨n,xx,_⟩ := ap_total w x x
  obtain ⟨v,⟨nz,_,vv,xv⟩,_⟩ := frame_complete w xx (fun h => live ((ah_anisotropic w xx).mp h))
  exact ⟨v,n,ap_swap w xv am_star_zero,vv,nz⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {sign : Bool} {c' d' k' u' v' : X}

/-- The removed component (c,u) is k times the pole (b,y).
    The remaining component (d,v) is incident with the pole. -/
def hs_drop (Q : X → X → Prop) (e o : X) (sign : Bool) (a x b y k c u d v : X) :=
  am_mul Q e o k b c ∧ am_mul Q e o k y u ∧
  IntrinsicSum Q c d a ∧ IntrinsicSum Q u v x ∧ hs_pair Q e o sign d v b y o

theorem hs_drop_value (w : rw_marked Q e o f M D P)
    (xy : hs_pair Q e o sign a x b y r) (yy : hs_pair Q e o sign b y b y j)
    (nj : ¬ SameRow Q j o) (h : hs_drop Q e o sign a x b y k c u d v) :
    hs_div Q e o r j k := by
  obtain ⟨kb,ky,cd,uv,vy⟩ := h
  obtain ⟨p,kp,_⟩ := am_total w (ad_axis w kb) j
  have po := ((an_group w).reversible.toProbeSum.zero (ra_origin w) p).2
  have pr := hs_unique w (hs_add w (hs_first w yy kb ky kp) vy cd uv po) xy
  exact (hs_div_exact w (hs_axis w yy) nj).mpr (am_move w kp am_refl am_refl pr)

/-- Only the pole must be nonnull for the decomposition. -/
theorem hs_drop_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (x : X) (yy : hs_pair Q e o sign b y b y j)
    (nj : ¬ SameRow Q j o) :
    ∃ k c u d v, hs_drop Q e o sign a x b y k c u d v := by
  have g := an_group w
  have rb := (hs_args w yy).1
  obtain ⟨r,xy⟩ := hs_total w sign ra rb x y
  obtain ⟨k,kj⟩ := ap_divide w (hs_axis w yy) (hs_axis w xy) nj
  obtain ⟨c,kb,_⟩ := am_total w (ad_axis w kj) b
  obtain ⟨u,ky,_⟩ := am_total w (ad_axis w kj) y
  obtain ⟨d,cd⟩ := g.reversible.onto c a
  obtain ⟨v,uv⟩ := g.reversible.onto u x
  have rd := az_diff_axis w (am_closed w kb rb) ra cd
  obtain ⟨l,vy⟩ := hs_total w sign rd rb v y
  obtain ⟨n,rl⟩ := g.reversible.toProbeSum.total r l
  have nr := hs_unique w (hs_add w (hs_first w yy kb ky kj) vy cd uv rl) xy
  have lo := g.cancel rl (g.reversible.toProbeSum.zero g.origin r).2 nr
  exact ⟨k,c,u,d,v,kb,ky,cd,uv,(hs_zero w vy).mp lo⟩

theorem hs_drop_unique (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (yy : hs_pair Q e o sign b y b y j) (nj : ¬ SameRow Q j o)
    (h : hs_drop Q e o sign a x b y k c u d v)
    (g : hs_drop Q e o sign a x b y k' c' u' d' v') :
    SameRow Q k k' ∧ SameRow Q c c' ∧ SameRow Q u u' ∧ SameRow Q d d' ∧ SameRow Q v v' := by
  obtain ⟨_,xy⟩ := hs_total w sign ra (hs_args w yy).1 x y
  have kk := hs_div_unique w (hs_drop_value w xy yy nj h) (hs_drop_value w xy yy nj g)
    am_refl am_refl
  obtain ⟨kb,ky,cd,uv,_⟩ := h
  obtain ⟨kb',ky',cd',uv',_⟩ := g
  have cc := am_congr w kb kb' kk am_refl
  have uu := am_congr w ky ky' kk am_refl
  have group := an_group w
  exact ⟨kk,cc,uu,group.cancel ((ag_rows w cc am_refl am_refl).mp cd) cd' am_refl,
    group.cancel ((ag_rows w uu am_refl am_refl).mp uv) uv' am_refl⟩

/-- Orthogonal decomposition and the discarded norm need only a
    nonnull pole. The input vector itself may be null. -/
theorem hs_decompose (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o sign a x a x i) (yy : hs_pair Q e o sign b y b y j)
    (nj : ¬ SameRow Q j o) (xy : hs_pair Q e o sign a x b y m)
    (yx : hs_pair Q e o sign b y a x n) (mn : am_mul Q e o m n s)
    (drop : hs_drop Q e o sign a x b y k c u d v) :
    ∃ p l, hs_pair Q e o sign d v c u o ∧ hs_pair Q e o sign c u d v o ∧
      hs_pair Q e o sign c u c u p ∧ hs_pair Q e o sign d v d v l ∧
      hs_pair Q e o sign a x d v l ∧ hs_pair Q e o sign d v a x l ∧
      IntrinsicSum Q p l i ∧ am_mul Q e o j p s ∧ hs_div Q e o s j p := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  have rj := hs_axis w yy
  have kj := (hs_div_exact w rj nj).mp (hs_drop_value w xy yy nj drop)
  obtain ⟨kb,ky,cd,uv,vy⟩ := drop
  have rk := ad_axis w ky
  obtain ⟨k',rk',kk',_⟩ := am_star_total w rk
  have vu := hs_second w vy kk' kb ky (am_zero_right w rk')
  have uv' := hs_swap w vu am_star_zero
  obtain ⟨rc,rd⟩ := hs_args w uv'
  obtain ⟨p,uu⟩ := hs_total w sign rc rc u u
  obtain ⟨l,vv⟩ := hs_total w sign rd rd v v
  have ux := hs_swap w (hs_add w uu vu cd uv (zero p).2) (hs_adjoint w uu uu)
  have vx := hs_swap w (hs_add w uv' vv cd uv (zero l).1) (hs_adjoint w vv vv)
  obtain ⟨z,pl⟩ := g.reversible.toProbeSum.total p l
  have total := (ag_rows w am_refl am_refl (hs_unique w (hs_add w ux vx cd uv pl) xx)).mp pl
  obtain ⟨_,kn,_⟩ := am_total w rk n
  have kp := am_move w kn am_refl am_refl (hs_unique w (hs_first w yx kb ky kn) ux)
  obtain ⟨_,jp,_⟩ := am_total w rj p
  have jp' := am_move w jp am_refl am_refl
    (am_congr w (am_compose w (aq_comm w kj rj) kp jp) mn am_refl am_refl)
  have xv := hs_add w uv' vv cd uv (zero l).1
  exact ⟨p,l,vu,uv',uu,vv,xv,vx,total,jp',
    (hs_div_exact w rj nj).mpr (aq_comm w jp' (hs_axis w uu))⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p q n m a b x d u v : X}

/-- On the entire plane the two mixed pairings plus the diagonal of the
    difference give the sum of the two original diagonals. -/
theorem plane_gap (w : rw_marked Q e o f M D P)
    (pn : ap_value Q e o p p n) (qm : ap_value Q e o q q m)
    (qx : IntrinsicSum Q q x p) (xd : ap_value Q e o x x d)
    (pq : ap_value Q e o p q a) (qp : ap_value Q e o q p b)
    (sum : IntrinsicSum Q n m u) (cross : IntrinsicSum Q a b v) :
    IntrinsicSum Q v d u := by
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,xq,_⟩ := ap_total w x q
  obtain ⟨_,ml'⟩ := total m l
  have ml := (ag_rows w am_refl am_refl (ap_unique w (ap_add w qm xq qx ml') pq)).mp ml'
  obtain ⟨k,ld⟩ := total l d
  have xp := ah_add_right w xq xd qx ld
  obtain ⟨_,bk'⟩ := total b k
  have bk := (ag_rows w am_refl am_refl (ap_unique w (ap_add w qp xp qx bk') pn)).mp bk'
  obtain ⟨_,bl⟩ := total b l
  have im := defect_assoc w bl (an_swap w ml) (an_swap w cross)
  have id' := defect_assoc w bl ld bk
  exact defect_assoc w (an_swap w im) id' (an_swap w sum)

/-- The diagonal of a difference vanishes exactly for equal plane rows. -/
theorem plane_distance (w : rw_marked Q e o f M D P) (p q : X) :
    ∃ x d, IntrinsicSum Q q x p ∧ ap_value Q e o x x d ∧
      (SameRow Q d o ↔ SameRow Q p q) := by
  have group := an_group w
  obtain ⟨x,qx⟩ := group.reversible.onto q p
  obtain ⟨d,xd,_⟩ := ap_total w x x
  have xp : SameRow Q x o ↔ SameRow Q p q :=
    ⟨fun h => am_rev ((rc_add_zero w h).mp qx),
      fun h => group.cancel qx (group.reversible.toProbeSum.zero (ra_origin w) q).2 h⟩
  exact ⟨x,d,qx,xd,(ah_anisotropic w xd).trans xp⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- On the negative affine chart it is the mixed trace that exceeds
    the diagonal sum. Their difference is the original squared distance. -/
theorem partner_trace (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o false e x e x i) (yy : hs_pair Q e o false e y e y j)
    (xy : hs_pair Q e o false e x e y a) (yx : hs_pair Q e o false e y e x b)
    (sum : IntrinsicSum Q i j u) (tr : IntrinsicSum Q a b t) :
    ∃ d, IntrinsicSum Q u d t ∧ ro_real_square Q e o d ∧
      (SameRow Q d o ↔ SameRow Q x y) := by
  obtain ⟨n,xn,ix⟩ := partner_complement w xx
  obtain ⟨m,ym,jy⟩ := partner_complement w yy
  obtain ⟨p,xp,ap⟩ := partner_complement w xy
  obtain ⟨q,yq,bq⟩ := partner_complement w yx
  have all := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,nm⟩ := all n m
  obtain ⟨_,pq⟩ := all p q
  obtain ⟨_,ee⟩ := all e e
  obtain ⟨v,d,yv,vv,zero⟩ := plane_distance w x y
  have gap := plane_gap w xn ym yv vv xp yq nm pq
  have diag := raq_medial w ix jy sum nm ee
  have mixed := raq_medial w ap bq tr pq ee
  exact ⟨d,az_difference w (an_swap w diag) (an_swap w mixed) gap,ro_diag w vv,zero⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- For the signed evaluation φ against y, the operator sends
    v to φ(u)v + φ(v)u. -/
def RankShift (Q : X → X → Prop) (e o : X) (sign : Bool) (y u v z : X) :=
  ∃ a b, SignedProbe Q e o sign y u a ∧ SignedProbe Q e o sign y v b ∧
    FrameSum Q e o v u a b z

/-- Change the second point by j in D C = φ(u)v + φ(v)u.
    The coefficient rule is D r + ψ(x) C = ψ(u)v + ψ(v)u.
    Neither the tensor formula nor any metric contraction is an input. -/
def CurvatureStep (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u j v r : X) :=
  ∃ d c a p q t, hs_pair Q e o sign e x e y d ∧ ConnectionRead Q e o sign x y u v c ∧
    SignedProbe Q e o sign j x a ∧ am_mul Q e o d r p ∧ am_mul Q e o a c q ∧
    RankShift Q e o sign j u v t ∧ IntrinsicSum Q p q t

theorem trace_rank_total (w : rw_marked Q e o f M D P) (sign : Bool) (y u v : X) :
    ∃ z, RankShift Q e o sign y u v z := by
  obtain ⟨a,ha⟩ := signed_total w sign y u
  obtain ⟨b,hb⟩ := signed_total w sign y v
  obtain ⟨z,hz⟩ := frame_sum_total w (signed_axis w ha) (signed_axis w hb) v u
  exact ⟨z,a,b,ha,hb,hz⟩

theorem curvature_total (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o) (u j v : X) :
    ∃ r, CurvatureStep Q e o sign x y u j v r := by
  obtain ⟨c,h⟩ := connection_total w base nd u v
  obtain ⟨a,g⟩ := signed_total w sign j x
  obtain ⟨q,ac,_⟩ := am_total w (signed_axis w g) c
  obtain ⟨t,m⟩ := trace_rank_total w sign j u v
  obtain ⟨p,qp⟩ := (an_group w).reversible.onto q t
  obtain ⟨r,dr⟩ := divide_vector w (hs_axis w base) nd p
  exact ⟨r,d,c,a,p,q,t,base,h,g,dr,ac,m,an_swap w qp⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {sign : Bool}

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

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Nonnegativity and the equality case of the compact Gram determinant.
    The pole must be nonzero. The other point may be the zero vector. -/
theorem form_cauchy (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o true a x a x i) (yy : hs_pair Q e o true b y b y j)
    (nj : ¬ SameRow Q j o) (xy : hs_pair Q e o true a x b y m)
    (yx : hs_pair Q e o true b y a x n) (ij : am_mul Q e o i j r) (mn : am_mul Q e o m n s) :
    ∃ g, IntrinsicSum Q s g r ∧ ro_real_square Q e o g ∧
      (SameRow Q g o ↔ ∃ h, hs_smul Q e o h (b,y) (a,x)) := by
  obtain ⟨k,c,u,d,v,drop⟩ := hs_drop_total w (hs_args w xx).1 x yy nj
  obtain ⟨p,l,_,_,_,ll,_,_,pl,jp,_⟩ := hs_decompose w xx yy nj xy yx mn drop
  obtain ⟨g,jl,_⟩ := am_total w (hs_axis w yy) l
  have add := ag_distrib w pl jp jl (aq_comm w ij (hs_axis w yy))
  refine ⟨g,add,ro_product w (compact_square w yy) (compact_square w ll) jl,?_⟩
  have zero : SameRow Q g o ↔ SameRow Q l o :=
    ⟨fun h => ((am_zero w jl).mp h).resolve_left nj,fun h => (am_zero w jl).mpr (.inr h)⟩
  exact zero.trans (((hs_zero w ll).trans (hs_anisotropic w)).trans (drop_zero_iff w yy nj drop))

theorem compact_cells (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (di : K x x i) (dj : K y y j) (ma : K x y a) (mb : K y x b) :
    CellBound Q e o x y i j a b := by
  obtain ⟨m,xx,mi⟩ := (hs_compact w).mp ((k' _ _ _).mp di)
  obtain ⟨n,yy,nj⟩ := (hs_compact w).mp ((k' _ _ _).mp dj)
  obtain ⟨u,xy,ua⟩ := (hs_compact w).mp ((k' _ _ _).mp ma)
  obtain ⟨v,yx,vb⟩ := (hs_compact w).mp ((k' _ _ _).mp mb)
  have pm := compact_positive w xx
  have pn := compact_positive w yy
  have uv := hs_adjoint w xy yx
  obtain ⟨p,mn,_⟩ := am_total w (hs_axis w xx) n
  obtain ⟨q,prod,_⟩ := am_total w (hs_axis w xy) v
  obtain ⟨r,ij,_⟩ := am_total w (cube_input w mi).2 j
  obtain ⟨s,ab,_⟩ := am_total w (cube_input w ua).2 b
  obtain ⟨h,add,nh,eq⟩ := form_cauchy w xx yy pn.2 xy yx mn prod
  obtain ⟨g,sg,ng,gh⟩ := cube_loss w (rr_norm w uv prod) (ro_times w pm pn mn)
    (hs_cube_product w ua vb prod ab) (hs_cube_product w mi nj mn ij) add nh
  exact ⟨cube_positive w mi pm,cube_positive w nj pn,cube_adjoint w uv ua vb,
    affine_cube_rows w xx xy mi ua,r,s,g,ij,ab,sg,ng,gh.trans (eq.trans (affine_multiple w))⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {g h : X}

/-- The spread is the mixed product divided by the diagonal product. -/
theorem read_products (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o sign e x e x i) (yy : hs_pair Q e o sign e y e y j)
    (xy : hs_pair Q e o sign e x e y a) (yx : hs_pair Q e o sign e y e x b)
    (ij : am_mul Q e o i j r) (ab : am_mul Q e o a b s)
    (read : hs_read Q e o sign e x e y q t) :
    (¬ SameRow Q r o) ∧ am_mul Q e o t r s ∧ IntrinsicSum Q q t e := by
  obtain ⟨_,_,_,_,_,_,xx',yy',xy',yx',ij',ab',nz,div,qt⟩ := read
  have same := am_congr w ij' ij (hs_unique w xx' xx) (hs_unique w yy' yy)
  have other := am_congr w ab' ab (hs_unique w xy' xy) (hs_unique w yx' yx)
  have ts := (hs_div_exact w (am_closed w ij' (hs_axis w yy')) nz).mp div
  exact ⟨fun h => nz (am_trans same h),am_move w ts am_refl same other,qt⟩

theorem radial_origin (w : rw_marked Q e o f M D P) (sign : Bool) (x : X) :
    hs_pair Q e o sign e x e o e ∧ hs_pair Q e o sign e o e x e := by
  obtain ⟨b,ob⟩ := hs_sign_total w sign o
  have eb := (rc_add_zero w ((hs_sign_zero w ob).mpr am_refl) (x := e) (y := e)).mpr am_refl
  exact ⟨(hs_affine w).mpr ⟨o,b,ap_null w (ra_origin w) x,ob,eb⟩,
    (hs_affine w).mpr ⟨o,b,ap_zero w x,ob,eb⟩⟩

/-- Either sign gives unit numerator at the origin. -/
theorem radial_inverse (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o sign e x e x i) (read : hs_read Q e o sign e x e o q t) :
    am_mul Q e o t i e := by
  obtain ⟨xo,ox⟩ := radial_origin w sign x
  exact (read_products w xx (radial_origin w sign o).1 xo ox
    (am_one_right w (hs_axis w xx)) am_one_left read).2.1

theorem radial_exists (w : rw_marked Q e o f M D P)
    (live : ¬ hs_pair Q e o sign e x e x o) : ∃ a u, hs_read Q e o sign e x e o a u :=
  (hs_domain w am_unit am_unit).mpr
    ⟨live,fun h => am_one_live w (hs_unique w (radial_origin w sign o).1 h)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}

/-- Emit any cube and its adjoint by reading a single compact cell
    in both orders. No new root is needed for this step. -/
theorem repeat_emit (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (cu : hs_cube Q e o c u) :
    ∃ p v, K p e u ∧ K e p v ∧ am_star Q e o u v := by
  have rc := (cube_input w cu).1
  obtain ⟨p,ep⟩ := (an_group w).reversible.onto e c
  have rp := az_diff_axis w am_unit rc ep
  obtain ⟨q,rq,pq,_⟩ := am_star_total w rp
  obtain ⟨b,eq⟩ := (an_group w).reversible.toProbeSum.total e q
  have cb := ap_star_add w am_star_one pq ep eq
  obtain ⟨v,bv,_⟩ := denominator_cube w (an_sum_axis w am_unit rq eq)
  have uv := cube_adjoint w cb cu bv
  have pe := ap_scalar w rp
  obtain ⟨i,ci,ciu⟩ := cu
  obtain ⟨j,bj,bjv⟩ := bv
  exact ⟨p,v,(k' _ _ _).mpr ⟨p,pe,c,i,ep,ci,ciu⟩,
    (k' _ _ _).mpr ⟨q,ap_swap w pe pq,b,j,eq,bj,bjv⟩,uv⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

theorem blend_unique (w : rw_marked Q e o f M D P)
    (p : FrameSum Q e o x y a b u) (q : FrameSum Q e o x y c d v)
    (ac : SameRow Q a c) (bd : SameRow Q b d) : SameRow Q u v := by
  obtain ⟨_,_,ax,by',sum⟩ := p
  obtain ⟨_,_,cx,dy,other⟩ := q
  exact (an_group w).single ((ag_rows w (am_congr w ax cx ac am_refl)
    (am_congr w by' dy bd am_refl) am_refl).mp sum) other

theorem blend_move (w : rw_marked Q e o f M D P)
    (p : FrameSum Q e o x y a b u) (xz : SameRow Q x z)
    (yt : SameRow Q y t) (uv : SameRow Q u v) : FrameSum Q e o z t a b v := by
  obtain ⟨_,_,ax,by',sum⟩ := p
  exact ⟨_,_,am_move w ax am_refl xz am_refl,am_move w by' am_refl yt am_refl,
    (ag_rows w am_refl am_refl uv).mp sum⟩

theorem blend_scale (w : rw_marked Q e o f M D P)
    (p : FrameSum Q e o x y a b u) (ta : am_mul Q e o t a i) (tb : am_mul Q e o t b j)
    (tu : am_mul Q e o t u v) : FrameSum Q e o x y i j v := by
  obtain ⟨l,m,ax,by',sum⟩ := p
  obtain ⟨_,tl,_⟩ := am_total w (ad_axis w tu) l
  obtain ⟨_,tm,_⟩ := am_total w (ad_axis w tu) m
  exact ⟨_,_,am_compose w ta ax tl,am_compose w tb by' tm,ag_distrib w sum tl tm tu⟩

theorem blend_sum (w : rw_marked Q e o f M D P)
    (p : FrameSum Q e o x y a b u) (q : FrameSum Q e o x y c d v)
    (ac : IntrinsicSum Q a c i) (bd : IntrinsicSum Q b d j)
    (uv : IntrinsicSum Q u v z) : FrameSum Q e o x y i j z := by
  obtain ⟨_,_,ax,by',sum⟩ := p
  obtain ⟨_,_,cx,dy,other⟩ := q
  obtain ⟨_,ix,_⟩ := am_total w (an_sum_axis w (ad_axis w ax) (ad_axis w cx) ac) x
  obtain ⟨_,jy,_⟩ := am_total w (an_sum_axis w (ad_axis w by') (ad_axis w dy) bd) y
  exact ⟨_,_,ix,jy,raq_medial w sum other (ad_right w (an_group w) ac ax cx ix)
    (ad_right w (an_group w) bd by' dy jy) uv⟩

theorem scalar_swap (w : rw_marked Q e o f M D P)
    (ax : am_mul Q e o a x i) (bx : am_mul Q e o b x j) (bi : am_mul Q e o b i t) :
    am_mul Q e o a j t := by
  obtain ⟨_,ab,_⟩ := am_total w (ad_axis w ax) b
  exact az_exchange w (aq_comm w ab (ad_axis w bx)) ab ax bx bi

theorem connection_cleared (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (h : ConnectionRead Q e o sign x y u v c)
    (pu : SignedProbe Q e o sign y u a) (pv : SignedProbe Q e o sign y v b)
    (dc : am_mul Q e o d c t) : FrameSum Q e o v u a b t := by
  obtain ⟨g,hg,_,p,_,_,k,other,hp,ua,gb,dk,_,l,ap,ku,sum⟩ := h
  obtain ⟨_,_,_,prior,pg,prod⟩ := (response_iff w).mp hg
  have dp := am_move w prod (hs_unique w prior base) (tilt_unique w pg hp) am_refl
  have dk' := am_move w dk (hs_unique w other base) am_refl am_refl
  obtain ⟨_,db,_⟩ := am_total w (hs_axis w base) k
  have kb := signed_unique w (signed_scale w (tilt_read w base hp gb dk') dp db) pv
  obtain ⟨_,av,_⟩ := am_total w (signed_axis w pu) v
  obtain ⟨_,lu,_⟩ := am_total w (hs_axis w base) l
  exact ⟨_,_,av,am_move w (am_compose w db ku lu) kb am_refl am_refl,
    ag_distrib w sum (scalar_swap w dp (am_move w ap (signed_unique w ua pu) am_refl am_refl) av) lu dc⟩

theorem connection_divide (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o)
    (h : ConnectionRead Q e o sign x y u v c) (pu : SignedProbe Q e o sign y u a)
    (pv : SignedProbe Q e o sign y v b) (id' : am_mul Q e o i d a)
    (kd : am_mul Q e o k d b) : FrameSum Q e o v u i k c := by
  obtain ⟨z,sum⟩ := frame_sum_total w (ad_axis w id') (ad_axis w kd) v u
  have rd := hs_axis w base
  obtain ⟨_,dz,_⟩ := am_total w rd z
  obtain ⟨_,dc,_⟩ := am_total w rd c
  have scaled := blend_scale w sum (aq_comm w id' rd) (aq_comm w kd rd) dz
  have eq := blend_unique w scaled (connection_cleared w base h pu pv dc) am_refl am_refl
  exact blend_move w sum am_refl am_refl ((am_cancel w nd dz dc).mpr eq)

theorem connection_unique (w : rw_marked Q e o f M D P)
    (h : ConnectionRead Q e o sign x y u v c) (g : ConnectionRead Q e o sign x y u v t) :
    SameRow Q c t := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
  have live : ¬ SameRow Q d o := by
    obtain ⟨_,resp,_⟩ := g
    exact fun z => ((response_iff w).mp resp).1 ((hs_zero w base).mp z)
  obtain ⟨_,a⟩ := signed_total w sign y u
  obtain ⟨_,b⟩ := signed_total w sign y v
  obtain ⟨_,dc,_⟩ := am_total w (hs_axis w base) c
  obtain ⟨_,dt,_⟩ := am_total w (hs_axis w base) t
  exact (am_cancel w live dc dt).mpr (blend_unique w
    (connection_cleared w base h a b dc) (connection_cleared w base g a b dt) am_refl am_refl)

theorem curvature_unique (w : rw_marked Q e o f M D P)
    (h : CurvatureStep Q e o sign x y u j v r) (g : CurvatureStep Q e o sign x y u j v s) :
    SameRow Q r s := by
  obtain ⟨d,_,_,_,_,_,base,first,pa,dr,ac,⟨_,_,pu,pv,t⟩,sum⟩ := h
  obtain ⟨_,_,_,_,_,_,other,second,pb,ks,bc,⟨_,_,gu,gv,l⟩,pair⟩ := g
  have qs := am_congr w ac bc (signed_unique w pa pb) (connection_unique w first second)
  have tl := blend_unique w t l (signed_unique w pu gu) (signed_unique w pv gv)
  have rs := (an_group w).cancel ((ag_rows w qs am_refl am_refl).mp (an_swap w sum))
    (an_swap w pair) tl
  obtain ⟨_,resp,_⟩ := first
  have live := fun z => ((response_iff w).mp resp).1 ((hs_zero w base).mp z)
  exact (am_cancel w live dr (am_move w ks (hs_unique w other base) am_refl am_refl)).mpr rs

/-- The combination uses signed probes of the two independent responses.
    Substitution in the defining coefficient equation proves it is the change. -/
theorem curvature_build (w : rw_marked Q e o f M D P)
    (gu : FirstResponse Q e o sign x y u p) (gv : FirstResponse Q e o sign x y v q)
    (jp : SignedProbe Q e o sign j p a) (jq : SignedProbe Q e o sign j q b)
    (r' : FrameSum Q e o v u a b r) : CurvatureStep Q e o sign x y u j v r := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
  have rd := hs_axis w base
  have nd := fun z => ((response_iff w).mp gu).1 ((hs_zero w base).mp z)
  obtain ⟨c,h⟩ := connection_total w base nd u v
  obtain ⟨m,pu⟩ := signed_total w sign y u
  obtain ⟨n,pv⟩ := signed_total w sign y v
  obtain ⟨i,id'⟩ := ap_divide w rd (signed_axis w pu) nd
  obtain ⟨k,kd⟩ := ap_divide w rd (signed_axis w pv) nd
  obtain ⟨z,jx⟩ := signed_total w sign j x
  obtain ⟨_,ju⟩ := signed_total w sign j u
  obtain ⟨_,jv⟩ := signed_total w sign j v
  have rz := signed_axis w jx
  obtain ⟨_,da,_⟩ := am_total w rd a
  obtain ⟨_,db,_⟩ := am_total w rd b
  obtain ⟨_,zi,_⟩ := am_total w rz i
  obtain ⟨_,zk,_⟩ := am_total w rz k
  obtain ⟨A,dr,_⟩ := am_total w rd r
  obtain ⟨B,zc,_⟩ := am_total w rz c
  obtain ⟨_,ab⟩ := (an_group w).reversible.toProbeSum.total A B
  exact ⟨d,c,z,A,B,_,base,h,jx,dr,zc,⟨_,_,ju,jv,blend_sum w
    (blend_scale w r' da db dr)
    (blend_scale w (connection_divide w base nd h pu pv id' kd) zi zk zc)
    (response_probed w base nd gu pu id' jp jx ju da zi)
    (response_probed w base nd gv pv kd jq jx jv db zk) ab⟩,ab⟩

theorem curvature_operator (w : rw_marked Q e o f M D P)
    (gu : FirstResponse Q e o sign x y u p) (gv : FirstResponse Q e o sign x y v q)
    (jp : SignedProbe Q e o sign j p a) (jq : SignedProbe Q e o sign j q b) :
    CurvatureStep Q e o sign x y u j v r ↔ FrameSum Q e o v u a b r := by
  refine ⟨?_,curvature_build w gu gv jp jq⟩
  intro h
  obtain ⟨_,g⟩ := frame_sum_total w (signed_axis w jp) (signed_axis w jq) v u
  exact blend_move w g am_refl am_refl (curvature_unique w (curvature_build w gu gv jp jq g) h)

theorem back_scale_vector (w : rw_marked Q e o f M D P)
    (p : ChartBack Q e o sign x y u v) (au : am_mul Q e o a u i)
    (av : am_mul Q e o a v j) : ChartBack Q e o sign x y i j := by
  obtain ⟨_,t,base,h,dt⟩ := p
  obtain ⟨_,at',_⟩ := am_total w (ad_axis w au) t
  exact ⟨_,_,base,tilt_scale w h au at',scalar_swap w dt at' av⟩

theorem back_sum_vector (w : rw_marked Q e o f M D P)
    (p : ChartBack Q e o sign x y u v) (q : ChartBack Q e o sign x y i j)
    (ui : IntrinsicSum Q u i a) (vj : IntrinsicSum Q v j b) :
    ChartBack Q e o sign x y a b := by
  obtain ⟨d,t,base,h,dt⟩ := p
  obtain ⟨_,s,other,g,ls⟩ := q
  obtain ⟨k,ts⟩ := (an_group w).reversible.toProbeSum.total t s
  obtain ⟨_,dk,_⟩ := am_total w (hs_axis w base) k
  have eq := (an_group w).single
    (ag_distrib w ts dt (am_move w ls (hs_unique w other base) am_refl am_refl) dk) vj
  exact ⟨d,k,base,tilt_sum w h g ui ts,am_move w dk am_refl am_refl eq⟩

theorem response_linear (w : rw_marked Q e o f M D P)
    (p : FirstResponse Q e o sign x y u i) (q : FirstResponse Q e o sign x y v j)
    (r : FrameSum Q e o u v a b t) (s : FrameSum Q e o i j a b z) :
    FirstResponse Q e o sign x y t z := by
  obtain ⟨live,h⟩ := (response_iff w).mp p
  obtain ⟨_,g⟩ := (response_iff w).mp q
  obtain ⟨_,_,au,bv,uv⟩ := r
  obtain ⟨_,_,ai,bj,ij⟩ := s
  exact (response_iff w).mpr ⟨live,back_sum_vector w
    (back_scale_vector w h ai au) (back_scale_vector w g bj bv) ij uv⟩

theorem trace_sign_sum (w : rw_marked Q e o f M D P)
    (ai : hs_sign Q o sign a i) (bj : hs_sign Q o sign b j) (ab : IntrinsicSum Q a b c) :
    IntrinsicSum Q i j s ↔ hs_sign Q o sign c s := by
  obtain ⟨k,ij,kc⟩ := hp_sign_sum w ai bj ab
  have ck := hs_reverse_sign w kc
  constructor
  · intro h
    have ks := (an_group w).single ij h
    exact hs_sign_scale w ck am_one_left (am_move w am_one_left am_refl am_refl ks)
  intro cs
  exact (ag_rows w am_refl am_refl (hs_sign_unique w ck cs am_refl)).mp ij

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- The same recovered squared radius gives both signed form diagonals. -/
theorem shell_equations (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x r) :
    (hs_pair Q e o true e x e x p ↔ IntrinsicSum Q e r p) ∧
    (hs_pair Q e o false e x e x m ↔ IntrinsicSum Q m r e) := by
  constructor
  · refine ⟨fun h => ?_,fun h => (hs_affine w).mpr ⟨r,r,xx,am_refl,h⟩⟩
    obtain ⟨a,b,xa,ab,eb⟩ := (hs_affine w).mp h
    exact (ag_rows w am_refl (am_trans (am_rev ab) (ap_unique w xa xx)) am_refl).mp eb
  constructor
  · intro h
    obtain ⟨a,b,xa,ab,eb⟩ := (hs_affine w).mp h
    exact (ag_rows w am_refl (ap_unique w xa xx) am_refl).mp (ro_back w eb (an_swap w ab))
  intro mr
  obtain ⟨v,rv⟩ := (an_group w).reversible.onto r o
  exact (hs_affine w).mpr ⟨r,v,xx,rv,ro_back w mr rv⟩

/-- The unit diagonal detects the base point on either returned table. -/
theorem shell_unit (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (K x x e ↔ SameRow Q x o) ∧ (L x x e ↔ SameRow Q x o) := by
  have oo := ap_zero w o
  have base := ac_unit w oo
  have hit (xo : SameRow Q x o) := ac_unit w (ap_compat w oo (am_rev xo) (am_rev xo) am_refl)
  constructor
  · refine ⟨fun h => ?_,fun z => (k' x x e).mpr (hit z).1⟩
    have xx := hs_single_diagonal (x:=o) (u:=x) w (.inl k') ⟨e,(k' o o e).mpr base.1,h⟩ oo
    exact (ah_anisotropic w xx).mp am_refl
  refine ⟨fun h => ?_,fun z => (l' x x e).mpr (hit z).2⟩
  have xx := hs_single_diagonal (x:=o) (u:=x) w (.inr l') ⟨e,(l' o o e).mpr base.2,h⟩ oo
  exact (ah_anisotropic w xx).mp am_refl

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d g h i j k l m n r s u v c x y z : X}
variable {sign : Bool} {a' b' d' m' n' : X}

/-- Applying the same sign to both factors preserves their product. -/
theorem signed_product_cancel (w : rw_marked Q e o f M D P)
    (rn : Aligned Q e n) (rm : Aligned Q e m) (nm : am_mul Q e o n m g)
    (nn : hs_sign Q o sign n n') (mm : hs_sign Q o sign m m') :
    am_mul Q e o n' m' g := by
  have rm' := hs_sign_axis w rm mm
  obtain ⟨_,left,_⟩ := am_total w rn m'
  obtain ⟨_,right,_⟩ := am_total w (hs_sign_axis w rn nn) m'
  have first := hs_sign_scale w mm nm left
  have second := hs_sign_scale w nn (aq_comm w left rm') (aq_comm w right rm')
  exact am_move w right am_refl am_refl (hs_sign_unique w second (hs_reverse_sign w first) am_refl)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- The kernel of the sixth power, without an enumeration. -/
def MuSix (Q : X → X → Prop) (e o z : X) :=
  ∃ t, hs_cube Q e o z t ∧ am_mul Q e o t t e

theorem sign_unit (w : rw_marked Q e o f M D P) (neg : IntrinsicSum Q e n o) :
    am_mul Q e o n n e := by
  have rn := az_diff_axis w am_unit (am_null w) neg
  obtain ⟨x,nn,_⟩ := am_total w rn n
  exact am_move w nn am_refl am_refl (an_unique w
    (ag_distrib w neg (am_one_right w rn) nn (am_zero_right w rn)) (an_swap w neg))

theorem sixth_norm (w : rw_marked Q e o f M D P)
    (root : MuSix Q e o z) : NormAt Q e o z e := by
  obtain ⟨t,cube,tt⟩ := root
  have rt := ad_axis w tt
  have star : am_star Q e o t t := by
    rcases an_order_two w tt with et|et
    · exact am_star_move w am_star_one et et
    exact an_self w et
  obtain ⟨a,zz,za⟩ := cube
  obtain ⟨v,_,zv,_⟩ := am_star_total w (ad_axis w zz)
  exact ⟨v,zv,hs_cube_modulus w star zv ⟨e,tt,am_one_right w rt⟩ ⟨a,zz,za⟩ tt⟩

/-- The two roots of X²-X+1. There is no primitive root parameter in
    the datum. The witness below uses the recovered square root of -3. -/
def SixthPair (Q : X → X → Prop) (e o u v : X) :=
  Aligned Q e v ∧ IntrinsicSum Q u v e ∧ am_mul Q e o u v e

theorem sixth_pair (w : rw_marked Q e o f M D P) :
    ∃ u v, SixthPair Q e o u v := by
  have g := an_group w
  obtain ⟨d,rd,dd,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨k,rk,dk,_⟩ := ah_sum w rd rd
  obtain ⟨m,km⟩ := g.reversible.onto k e
  obtain ⟨t,rt,sq⟩ := rr_root w (az_diff_axis w rk am_unit km)
  obtain ⟨a,ra,et,_⟩ := ah_sum w am_unit rt
  obtain ⟨b,bt⟩ := g.reversible.onto t e
  have rb := az_diff_axis w rt am_unit bt
  have ab := defect_assoc w et bt dd
  obtain ⟨j,tj,_⟩ := am_total w ra t
  have tj' := ad_right w g et am_one_left sq tj
  obtain ⟨l,al,_⟩ := am_total w ra b
  have ja := ag_distrib w bt tj al (am_one_right w ra)
  have kj := az_rotate w km (an_swap w tj') et
  have prod := am_move w al am_refl am_refl (g.cancel ja (an_swap w kj) am_refl)
  obtain ⟨u,du⟩ := ap_divide w rd ra (ri_two_live w dd)
  obtain ⟨v,dv⟩ := ap_divide w rd rb (ri_two_live w dd)
  have ru := ad_axis w du
  have rv := ad_axis w dv
  have uu := (ri_double w dd).mp (aq_comm w du rd)
  have vv := (ri_double w dd).mp (aq_comm w dv rd)
  obtain ⟨z,uv⟩ := g.reversible.toProbeSum.total u v
  have sum := (ag_rows w am_refl am_refl (ri_half_unique w
    (raq_medial w uu vv uv uv ab) dd am_refl)).mp uv
  obtain ⟨h,ph,_⟩ := am_total w ru v
  obtain ⟨i,hi⟩ := g.reversible.toProbeSum.total h h
  obtain ⟨j,hj,_⟩ := am_total w ra v
  have ij := g.single (ad_right w g uu ph ph hj) hi
  have ie := ri_half_unique w (ag_distrib w vv hj hj prod) dk am_refl
  exact ⟨u,v,rv,sum,am_move w ph am_refl am_refl
    (ri_half_unique w hi dd (am_trans (am_rev ij) ie))⟩

theorem sixth_reverse (w : rw_marked Q e o f M D P) (pair : SixthPair Q e o u v) :
    SixthPair Q e o v u :=
  ⟨ad_axis w pair.2.2,an_swap w pair.2.1,aq_comm w pair.2.2 pair.1⟩

theorem sixth_square (w : rw_marked Q e o f M D P) (pair : SixthPair Q e o u v)
    (neg : IntrinsicSum Q v b o) : am_mul Q e o u u b := by
  obtain ⟨_,sum,uv⟩ := pair
  have ru := ad_axis w uv
  obtain ⟨x,xx,_⟩ := am_total w ru u
  have add := ag_distrib w sum xx uv (am_one_right w ru)
  exact am_move w xx am_refl am_refl (am_rev ((an_group w).cancel
    (ro_back w sum neg) (an_swap w add) am_refl))

theorem sixth_cube (w : rw_marked Q e o f M D P) (pair : SixthPair Q e o u v)
    (neg : IntrinsicSum Q e n o) : hs_cube Q e o u n := by
  obtain ⟨b,vb⟩ := (an_group w).reversible.onto v o
  have ru := ad_axis w pair.2.2
  obtain ⟨_,ub,_⟩ := am_total w ru b
  exact ⟨b,sixth_square w pair vb,am_move w ub am_refl am_refl
    (an_unique w (ag_distrib w vb pair.2.2 ub (am_zero_right w ru)) neg)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- Pair the chart response to a displacement with a second direction.
    The two chart points may differ. -/
def TangentPair (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v a : X) :=
  ∃ p, FirstResponse Q e o sign x y u p ∧ ap_value Q e o p v a

/-- Lower the last index of the mixed coefficient of the connection. -/
def CurvatureTensor (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u j v l s : X) :=
  ∃ r, CurvatureStep Q e o sign x y u j v r ∧ TangentPair Q e o sign x y r l s

theorem tangent_read (w : rw_marked Q e o f M D P)
    (h : TangentPair Q e o sign x y u j a) (gu : FirstResponse Q e o sign x y u p) :
    ap_value Q e o p j a := by
  obtain ⟨_,g,r⟩ := h
  exact ap_compat w r (metric_unique w ((response_iff w).mp g) ((response_iff w).mp gu))
    am_refl am_refl

/-- The signed sum of the two products of metric readings. -/
def SpaceValue (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u j v l s : X) :=
  ∃ a b c d i k t, TangentPair Q e o sign x y u j a ∧ TangentPair Q e o sign x y v l b ∧
    TangentPair Q e o sign x y v j c ∧ TangentPair Q e o sign x y u l d ∧
    am_mul Q e o a b i ∧ am_mul Q e o c d k ∧ IntrinsicSum Q i k t ∧ hs_sign Q o sign t s

theorem tangent_axis (_w : rw_marked Q e o f M D P)
    (h : TangentPair Q e o sign x y u v a) : Aligned Q e a := by
  obtain ⟨_,_,r⟩ := h
  exact r.1

/-- Evaluate a given change against l, without choosing a preferred
    representative for any of the four metric readings. -/
theorem curvature_evaluate (w : rw_marked Q e o f M D P)
    (h : CurvatureStep Q e o sign x y u j v r)
    (uj : TangentPair Q e o sign x y u j a) (vl : TangentPair Q e o sign x y v l b)
    (vj : TangentPair Q e o sign x y v j c) (ul : TangentPair Q e o sign x y u l d)
    (ab : am_mul Q e o a b i) (cd : am_mul Q e o c d k) (ik : IntrinsicSum Q i k t) :
    TangentPair Q e o sign x y r l s ↔ hs_sign Q o sign t s := by
  obtain ⟨p,gu,pj⟩ := uj
  obtain ⟨q,gv,qj⟩ := vj
  obtain ⟨A,sa⟩ := hs_sign_total w sign a
  obtain ⟨C,sc⟩ := hs_sign_total w sign c
  have jp : SignedProbe Q e o sign j p A := ⟨a,pj,sa⟩
  have jq : SignedProbe Q e o sign j q C := ⟨c,qj,sc⟩
  have ra := signed_axis w jp
  have rc := signed_axis w jq
  obtain ⟨z,sum⟩ := frame_sum_total w ra rc q p
  have gz := response_linear w gv gu ((curvature_operator w gu gv jp jq).mp h) sum
  obtain ⟨_,_,aq,cp,zsum⟩ := sum
  obtain ⟨B,Ab,_⟩ := am_total w ra b
  obtain ⟨E,Cd,_⟩ := am_total w rc d
  have iff' := trace_sign_sum (s:=s) w (signed_term w sa ab Ab (tangent_axis w vl))
    (signed_term w sc cd Cd (tangent_axis w ul)) ik
  have pair {m : X} (add : IntrinsicSum Q B E m) : ap_value Q e o z l m :=
    ap_add w (ap_linear w (tangent_read w vl gv) aq Ab)
      (ap_linear w (tangent_read w ul gu) cp Cd) zsum add
  constructor
  · intro sl
    obtain ⟨_,add⟩ := (an_group w).reversible.toProbeSum.total B E
    exact iff'.mp ((ag_rows w am_refl am_refl
      (ap_unique w (pair add) (tangent_read w sl gz))).mp add)
  exact fun ts => ⟨z,gz,pair (iff'.mpr ts)⟩

theorem tangent_unique (w : rw_marked Q e o f M D P)
    (h : TangentPair Q e o sign x y u v a) (g : TangentPair Q e o sign x y u v b) :
    SameRow Q a b := by
  obtain ⟨_,s,r⟩ := h
  obtain ⟨_,t,z⟩ := g
  have same := metric_unique w ((response_iff w).mp s) ((response_iff w).mp t)
  exact ap_unique w (ap_compat w r same am_refl am_refl) z

theorem tangent_total (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o) (u v : X) :
    ∃ a, TangentPair Q e o sign x y u v a := by
  obtain ⟨p,up⟩ := metric_solve w base nd u
  obtain ⟨a,pv,_⟩ := ap_total w p v
  exact ⟨a,p,(response_iff w).mpr up,pv⟩

/-- The full four-direction formula. Regularity is recovered from
    either side of the equivalence. -/
theorem curvature_tensor (w : rw_marked Q e o f M D P) :
    CurvatureTensor Q e o sign x y u j v l s ↔ SpaceValue Q e o sign x y u j v l s := by
  constructor
  · rintro ⟨r,h,sl⟩
    have regular := sl
    obtain ⟨_,⟨_,_,_,_,_,base,nd,_⟩,_⟩ := regular
    obtain ⟨a,uj⟩ := tangent_total w base nd u j
    obtain ⟨b,vl⟩ := tangent_total w base nd v l
    obtain ⟨c,vj⟩ := tangent_total w base nd v j
    obtain ⟨d,ul⟩ := tangent_total w base nd u l
    obtain ⟨i,ab,_⟩ := am_total w (tangent_axis w uj) b
    obtain ⟨k,cd,_⟩ := am_total w (tangent_axis w vj) d
    obtain ⟨t,ik⟩ := (an_group w).reversible.toProbeSum.total i k
    exact ⟨a,b,c,d,i,k,t,uj,vl,vj,ul,ab,cd,ik,(curvature_evaluate w h uj vl vj ul ab cd ik).mp sl⟩
  rintro ⟨_,_,_,_,_,_,_,uj,vl,vj,ul,ab,cd,ik,ts⟩
  have regular := uj
  obtain ⟨_,⟨_,_,_,_,_,base,nd,_⟩,_⟩ := regular
  obtain ⟨r,h⟩ := curvature_total w base nd u j v
  exact ⟨r,h,(curvature_evaluate w h uj vl vj ul ab cd ik).mpr ts⟩

/-- Clearing the two denominators leaves one signed product. -/
theorem tangent_formula (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (h : TangentPair Q e o sign x y u v a)
    (uv : ap_value Q e o u v b) (uy : ap_value Q e o u y l) (xv : ap_value Q e o x v r)
    (lr : am_mul Q e o l r t) (tm : hs_sign Q o sign t m)
    (dd : am_mul Q e o d d i) (ia : am_mul Q e o i a j) (db : am_mul Q e o d b n) :
    IntrinsicSum Q j m n := by
  obtain ⟨_,first,pv⟩ := h
  obtain ⟨s,ls⟩ := hs_sign_total w sign l
  have rs := hs_sign_axis w uy.1 ls
  obtain ⟨k,sk,_⟩ := am_total w rs r
  have km := hs_sign_unique w (hs_sign_scale w ls (aq_comm w lr xv.1)
    (aq_comm w sk xv.1)) tm am_refl
  exact metric_tensor w base ((response_iff w).mp first) ⟨l,uy,ls⟩ uv xv pv
    dd ia (am_move w sk am_refl am_refl km) db

/-- Swapping both the chart points and directions gives the adjoint.
    This includes Hermitian symmetry on each regular diagonal. -/
theorem tangent_adjoint (w : rw_marked Q e o f M D P)
    (h : TangentPair Q e o sign x y u v a) (g : TangentPair Q e o sign y x v u b) :
    am_star Q e o a b := by
  obtain ⟨d,xy⟩ := hs_total w sign am_unit am_unit x y
  obtain ⟨c,yx⟩ := hs_total w sign am_unit am_unit y x
  have dc := hs_adjoint w xy yx
  have rd := hs_axis w xy
  have rc := hs_axis w yx
  obtain ⟨i,dd,_⟩ := am_total w rd d
  obtain ⟨k,cc,_⟩ := am_total w rc c
  have ik := ac_star_product w dc dc dd cc
  have rk := am_closed w cc rc
  obtain ⟨p,uv,_⟩ := ap_total w u v
  obtain ⟨q,vu,_⟩ := ap_total w v u
  obtain ⟨l,uy,_⟩ := ap_total w u y
  obtain ⟨r,xv,_⟩ := ap_total w x v
  obtain ⟨L,yu,_⟩ := ap_total w y u
  obtain ⟨R,vx,_⟩ := ap_total w v x
  obtain ⟨t,lr,_⟩ := am_total w uy.1 r
  obtain ⟨T,RL,_⟩ := am_total w vx.1 L
  obtain ⟨m,tm⟩ := hs_sign_total w sign t
  obtain ⟨M',TM⟩ := hs_sign_total w sign T
  have mM := hs_sign_star w (am_anti w (ah_symmetric w uy yu)
    (ah_symmetric w xv vx) lr RL) tm TM
  obtain ⟨j,ia,_⟩ := am_total w (am_closed w dd rd) a
  obtain ⟨J,kb,_⟩ := am_total w rk b
  obtain ⟨n,dp,_⟩ := am_total w rd p
  obtain ⟨N',cq,_⟩ := am_total w rc q
  have nN := ac_star_product w dc (ah_symmetric w uv vu) dp cq
  have left := tangent_formula w xy h uv uy xv lr tm dd ia dp
  have right := tangent_formula w yx g vu vx yu RL TM cc kb cq
  obtain ⟨z,_,az,_⟩ := am_star_total w (tangent_axis w h)
  obtain ⟨s,kz,_⟩ := am_total w rk z
  obtain ⟨U,sM⟩ := (an_group w).reversible.toProbeSum.total s M'
  have uN := am_star_congr w (ap_star_add w (ac_star_product w ik az ia kz) mM left sM) nN am_refl
  have sJ := (an_group w).cancel (an_swap w sM) (an_swap w right) uN
  obtain ⟨_,first,_⟩ := g
  have nc := fun zero => ((response_iff w).mp first).1 ((hs_zero w yx).mp zero)
  have nk := fun zero => ((am_zero w cc).mp zero).elim nc nc
  exact am_star_move w az am_refl ((am_cancel w nk kz kb).mpr sJ)

/-- The crossed term is the scalar norm of the mixed reading.
    A regular chart follows from the supplied first response. -/
theorem space_bisection (w : rw_marked Q e o f M D P)
    (hu : TangentPair Q e o sign x x u u a) (hv : TangentPair Q e o sign x x v v b)
    (hvU : TangentPair Q e o sign x x v u c) :
    SpaceValue Q e o sign x x u u v v s ↔ ∃ i k t, am_mul Q e o a b i ∧
      NormAt Q e o c k ∧ IntrinsicSum Q i k t ∧ hs_sign Q o sign t s := by
  constructor
  · rintro ⟨_,_,_,d,i,k,t,uu,vv,vu,uv,ab,cd,ik,ts⟩
    exact ⟨i,k,t,am_move w ab (tangent_unique w uu hu) (tangent_unique w vv hv) am_refl,
      ⟨d,tangent_adjoint w hvU uv,am_move w cd (tangent_unique w vu hvU) am_refl am_refl⟩,
      ik,ts⟩
  rintro ⟨i,k,t,ab,⟨d,star,cd⟩,ik,ts⟩
  have regular := hu
  obtain ⟨_,⟨_,_,_,_,_,base,nd,_⟩,_⟩ := regular
  obtain ⟨z,uv⟩ := tangent_total w base nd u v
  have dz := am_star_congr w star (tangent_adjoint w hvU uv) am_refl
  exact ⟨a,b,c,z,i,k,t,hu,hv,hvU,uv,ab,am_move w cd am_refl dz am_refl,ik,ts⟩

theorem tensor_bisection (w : rw_marked Q e o f M D P)
    (hu : TangentPair Q e o sign x x u u a) (hv : TangentPair Q e o sign x x v v b)
    (vu : TangentPair Q e o sign x x v u c) :
    CurvatureTensor Q e o sign x x u u v v s ↔ ∃ i k t, am_mul Q e o a b i ∧
      NormAt Q e o c k ∧ IntrinsicSum Q i k t ∧ hs_sign Q o sign t s :=
  (curvature_tensor w).trans (space_bisection w hu hv vu)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Complete the square around a self-adjoint scalar i.
    Here t=a+a* and v=|a|²+i². -/
theorem diagonal_offset (w : rw_marked Q e o f M D P)
    (fixed : am_star Q e o i i) (star : am_star Q e o a b)
    (ii : am_mul Q e o i i k) (ab : am_mul Q e o a b s)
    (tr : IntrinsicSum Q a b t) (it : am_mul Q e o i t l) (sum : IntrinsicSum Q s k v) :
    ∃ p, ro_real_square Q e o p ∧ IntrinsicSum Q l p v ∧ (SameRow Q p o ↔ SameRow Q a i) := by
  have ri := am_star_axis w fixed
  obtain ⟨_,ia,_⟩ := am_total w ri a
  obtain ⟨_,ib,_⟩ := am_total w ri b
  obtain ⟨x,p,ix,xx,zero⟩ := plane_distance w a i
  have aa := norm_pair_axis w (p:=a) (n:=s) ⟨b,star,ab⟩
  have dd := norm_pair_axis w (p:=i) (n:=k) ⟨i,fixed,ii⟩
  have ad := hs_pair_product w fixed (aq_comm w ia (am_star_axis w star))
  have da := hs_pair_product w (am_star_rev w star) ib
  exact ⟨p,ro_diag w xx,plane_gap w aa dd ix xx ad da sum (ag_distrib w tr ia ib it),zero⟩

/-- With the first point in the ball, |h(x,y)|² minus h(x,x)h(y,y)
    is h(x,x) times the squared distance plus |h(x,y)−h(x,x)|².
    The other point need not lie in the ball. -/
theorem ball_cauchy (w : rw_marked Q e o f M D P)
    (ball : rball Q e o x)
    (xx : hs_pair Q e o false e x e x i) (yy : hs_pair Q e o false e y e y j)
    (xy : hs_pair Q e o false e x e y a) (yx : hs_pair Q e o false e y e x b)
    (ij : am_mul Q e o i j r) (ab : am_mul Q e o a b s) :
    ∃ g, IntrinsicSum Q r g s ∧ ro_real_square Q e o g ∧
      (SameRow Q g o ↔ SameRow Q x y) := by
  have all := (an_group w).reversible.toProbeSum.total
  have ri := hs_axis w xx
  have pi := (hs_ball w xx).mp ball
  obtain ⟨u,sum⟩ := all i j
  obtain ⟨t,tr⟩ := all a b
  obtain ⟨d,dist,nd,zero⟩ := partner_trace w xx yy xy yx sum tr
  obtain ⟨k,ii,_⟩ := am_total w ri i
  obtain ⟨l,it,_⟩ := am_total w ri t
  obtain ⟨m,iu,_⟩ := am_total w ri u
  obtain ⟨n,id',_⟩ := am_total w ri d
  obtain ⟨v,sk⟩ := all s k
  obtain ⟨p,np,lp,eq⟩ := diagonal_offset w (ro_self w pi.1) (hs_adjoint w xy yx) ii ab tr it sk
  obtain ⟨g,ng⟩ := all n p
  have mg := az_rotate w (ag_distrib w dist iu id' it) ng lp
  have gr := az_difference w mg (an_swap w sk) (ag_distrib w sum ii ij iu)
  have nn := ro_product w pi.1 nd id'
  refine ⟨g,an_swap w gr,ro_add w nn np ng,?_,?_⟩
  · intro go
    have no := (ro_proper w nn np ((ag_rows w am_refl am_refl go).mp ng)).1
    exact zero.mp (((am_zero w id').mp no).resolve_left pi.2)
  intro same
  have po := eq.mpr (hs_unique w xy (hs_move w xx am_refl am_refl am_refl same))
  exact am_trans (am_rev ((rc_add_zero w po).mp ng)) ((am_zero w id').mpr (.inr (zero.mpr same)))

theorem partner_cells (w : rw_marked Q e o f M D P)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (bx : rball Q e o x) (by' : rball Q e o y)
    (di : L x x i) (dj : L y y j) (ma : L x y a) (mb : L y x b) :
    CellBound Q e o x y i j a b := by
  obtain ⟨m,I,xx,mi,ii⟩ := partner_factor w bx bx ((l' _ _ _).mp di)
  obtain ⟨n,J,yy,nj,jj⟩ := partner_factor w by' by' ((l' _ _ _).mp dj)
  obtain ⟨u,A,xy,ua,aa⟩ := partner_factor w bx by' ((l' _ _ _).mp ma)
  obtain ⟨v,B,yx,vb,bb⟩ := partner_factor w by' bx ((l' _ _ _).mp mb)
  have pm := (hs_ball w xx).mp bx
  have pn := (hs_ball w yy).mp by'
  have uv := hs_adjoint w xy yx
  obtain ⟨p,mn,_⟩ := am_total w (hs_axis w xx) n
  obtain ⟨q,prod,_⟩ := am_total w (hs_axis w xy) v
  obtain ⟨R,mix,_⟩ := am_total w (ad_axis w ii) J
  obtain ⟨S,alt,_⟩ := am_total w (ad_axis w aa) B
  obtain ⟨r,ij,_⟩ := am_total w (ad_axis w (am_reverse w ii)) j
  obtain ⟨s,ab,_⟩ := am_total w (ad_axis w (am_reverse w aa)) b
  obtain ⟨h,add,nh,eq⟩ := ball_cauchy w bx xx yy xy yx mn prod
  have pq := ro_times w pm pn mn
  have pr := hs_cube_product w mi nj mn mix
  obtain ⟨k,rk,nk,kh⟩ := cube_loss w pq.1 (ro_rise w nh pq (an_swap w add))
    pr (hs_cube_product w ua vb prod alt) add nh
  obtain ⟨g,sg,ng,gk⟩ := inverse_loss w (cube_positive w pr pq)
    (aq_quad w ii jj mix ij am_one_left) (aq_quad w aa bb alt ab am_one_left) rk nk
  exact ⟨inverse_positive w (cube_positive w mi pm) ii,inverse_positive w (cube_positive w nj pn) jj,
    inverse_adjoint w (cube_adjoint w uv ua vb) aa bb,
    fun same => ac_recip_unique w (.inr aa) (.inr ii) (affine_cube_rows w xx xy mi ua same),
    r,s,g,ij,ab,sg,ng,gk.trans (kh.trans eq)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

theorem cube_same (w : rw_marked Q e o f M D P)
    (h : hs_cube Q e o a x) (g : hs_cube Q e o a y) : SameRow Q x y := by
  obtain ⟨_,aa,ax⟩ := h
  obtain ⟨_,bb,by'⟩ := g
  exact am_congr w ax by' am_refl (am_congr w aa bb am_refl am_refl)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}

/-- The reciprocal of a cube is a cube, including the convention
    for a vanishing denominator. Preserve the given output name. -/
theorem repeat_inverse (w : rw_marked Q e o f M D P)
    (at' : hs_cube Q e o a t) (inv : ac_recip Q e o t x) :
    ∃ b, hs_cube Q e o b x := by
  rcases inv with ⟨_,xo⟩|tx
  · exact ⟨o,o,am_zero_left,am_move w am_zero_left am_refl am_refl (am_rev xo)⟩
  have nt : ¬ SameRow Q t o := fun h => am_one_live w ((am_zero w tx).mpr (.inl h))
  obtain ⟨b,rb,_,_,ab,_⟩ := am_inverse w (cube_input w at').1
    (fun h => nt ((hs_cube_zero w at').mpr h))
  obtain ⟨j,bj,_⟩ := denominator_cube w rb
  obtain ⟨u,tj,_⟩ := am_total w (ad_axis w tx) j
  have one := cube_same w (hs_cube_product w at' bj ab tj) ⟨e,am_one_left,am_one_left⟩
  have jx := (am_cancel w nt tj tx).mpr one
  obtain ⟨d,bb,bd⟩ := bj
  exact ⟨b,d,bb,am_move w bd am_refl am_refl jx⟩

theorem repeat_label (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hx : ∃ a b, K a b x ∨ L a b x) : ∃ a, hs_cube Q e o a x := by
  obtain ⟨a,b,h|h⟩ := hx
  · obtain ⟨d,_,dx⟩ := (hs_compact w).mp ((k' _ _ _).mp h)
    exact ⟨d,dx⟩
  obtain ⟨_,_,_,dt,tx⟩ := (hs_partner w).mp ((l' _ _ _).mp h)
  exact repeat_inverse w dt tx

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a d q s t u x y : X} {sign : Bool}
variable {R : (X × X) → (X × X) → Prop}

/-- At the origin the numerator is one. Here s is the squared length,
    a is εs, d is 1+εs and t is η. Retain the non-null domain of the
    actual reading, including on the negative face outside the ball. -/
theorem zonal_coordinate (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x s) (sgn : hs_sign Q o sign s a) (base : IntrinsicSum Q e a d) :
    hs_read Q e o sign e x e o q t ↔
      ¬ SameRow Q d o ∧ IntrinsicSum Q q t e ∧ am_mul Q e o d t e ∧ am_mul Q e o d q a := by
  have diag : hs_pair Q e o sign e x e x d := (hs_affine w).mpr ⟨s,a,xx,sgn,base⟩
  have rd := hs_axis w diag
  have oo := (radial_origin w sign o).1
  obtain ⟨xo,ox⟩ := radial_origin w sign x
  constructor
  · intro read
    obtain ⟨nd,td,qt⟩ := read_products w diag oo xo ox (am_one_right w rd) am_one_left read
    have dt := am_reverse w td
    obtain ⟨b,dq,_⟩ := am_total w rd q
    have eb := ag_distrib w (an_swap w qt) dt dq (am_one_right w rd)
    exact ⟨nd,qt,dt,am_move w dq am_refl am_refl ((an_group w).cancel eb base am_refl)⟩
  rintro ⟨nd,qt,dt,_⟩
  exact ⟨d,e,e,e,d,e,diag,oo,xo,ox,am_one_right w rd,am_one_left,nd,
    (hs_div_exact w rd nd).mpr (am_reverse w dt),qt⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {h : X}

/-- Cubing the reciprocal t of D gives the reciprocal of D³. -/
theorem zonal_cube_inverse (w : rw_marked Q e o f M D P)
    (dt : am_mul Q e o d t e) (dc : hs_cube Q e o d c) (tm : hs_cube Q e o t m) :
    am_mul Q e o c m e := by
  obtain ⟨r,cm,_⟩ := am_total w (cube_input w dc).2 m
  have er := hs_cube_product w dc tm dt cm
  exact am_move w cm am_refl am_refl (cube_same w er ⟨e,am_one_left,am_one_left⟩)

/-- On either radial face, the determinant of the actual metric is t³.
    A signed reading has already excluded the singular denominator. -/
theorem zonal_metric_iff (w : rw_marked Q e o f M D P)
    (read : hs_read Q e o sign e x e o q t) :
    PlaneDet Q e o f (ChartMetric Q e o sign x x) m ↔ hs_cube Q e o t m := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x x
  have td := radial_inverse w base read
  have dt := am_reverse w td
  obtain ⟨c,dc,_⟩ := denominator_cube w (ad_axis w dt)
  refine (metric_det w base dc).trans ⟨?_,zonal_cube_inverse w dt dc⟩
  intro cm
  obtain ⟨u,tu,_⟩ := denominator_cube w (ad_axis w td)
  have cu := zonal_cube_inverse w dt dc tu
  have nc := fun z => am_one_live w ((am_zero w cm).mpr (.inl z))
  obtain ⟨b,tt,tb⟩ := tu
  exact ⟨b,tt,am_move w tb am_refl am_refl ((am_cancel w nc cu cm).mpr am_refl)⟩

theorem zonal_response_iff (w : rw_marked Q e o f M D P)
    (read : hs_read Q e o sign e x e o q t) :
    PlaneDet Q e o f (FirstResponse Q e o sign x x) m ↔ hs_cube Q e o t m :=
  (response_det w).trans (zonal_metric_iff w read)

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
