import ArrowGeometry

/-! The common radial order and the next extremal measurement. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}

/-- Positive division for the recovered order, with row uniqueness. -/
theorem thermal_divide (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (pp : ro_positive Q e o p) :
    ∃ y, ro_positive Q e o y ∧ am_mul Q e o d y p ∧
      ∀ z, am_mul Q e o d z p ↔ SameRow Q z y := by
  have rd := am_star_axis w (ro_self w pd.1)
  obtain ⟨y,yd⟩ := ap_divide w rd (am_star_axis w (ro_self w pp.1)) pd.2
  have dy := aq_comm w yd rd
  have py : ro_positive Q e o y :=
    ⟨ro_quot w pd.1 pp.1 pd.2 yd,fun z => pp.2 ((am_zero w yd).mpr (.inl z))⟩
  exact ⟨y,py,dy,fun _ => ⟨fun dz => (am_cancel w pd.2 dz dy).mpr am_refl,
    fun zy => am_move w dy am_refl (am_rev zy) am_refl⟩⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Multiplication by the recovered double of the unit. -/
theorem thermal_twice (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (ab : IntrinsicSum Q a a b) : am_mul Q e o r a b := by
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨z,ra,_⟩ := am_total w (am_star_axis w (ro_self w pr.1)) a
  exact am_move w ra am_refl am_refl ((an_group w).single
    (ad_right w (an_group w) two am_one_left am_one_left ra) ab)

/-- Contact is exactly unit pairing at the given positive diagonal. -/
theorem thermal_contact_one (w : rw_marked Q e o f M D P) (ee : Q e e) :
    Q x y ↔ ap_value Q e o x y e := by
  refine ⟨?_,fun hit => (ap_contact hit).mpr ee⟩
  intro xy
  obtain ⟨a,hit,_⟩ := ap_total w x y
  have ae := (ac_level w hit.1 am_unit ee).mpr ((ap_contact hit).mp xy)
  exact ap_compat w hit am_refl am_refl ae

/-- The full partner table returns the blank at precisely the contacts.
    No pair inside the open ball can give that reading. All contacts
    have the same compact cell as the unit diagonal. -/
theorem thermal_contact_cell (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    K o o e ∧ ∀ x y, (L x y o ↔ Q x y) ∧
      (Q x y → (¬ (rball Q e o x ∧ rball Q e o y)) ∧ ∀ a, K x y a ↔ K e e a) := by
  refine ⟨(k' _ _ _).mpr (ac_unit w (ap_zero w o)).1,?_⟩
  intro x y
  refine ⟨((l' _ _ _).trans (rball_pole_iff w)).trans (thermal_contact_one w ee).symm,?_⟩
  intro xy
  have hit := (thermal_contact_one w ee).mp xy
  have unit := ap_scalar w (e:=e) am_unit
  refine ⟨fun pair => rball_avoid w pair.1 pair.2 hit,?_⟩
  intro a
  refine (k' _ _ _).trans (Iff.trans ?_ (k' _ _ _).symm)
  constructor
  · rintro ⟨z,xz,shift⟩
    exact ⟨z,ap_compat w unit am_refl am_refl (ap_unique w hit xz),shift⟩
  rintro ⟨z,ez,shift⟩
  exact ⟨z,ap_compat w hit am_refl am_refl (ap_unique w unit ez),shift⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

/-- The negative curvature component in the radial vector and a
    perpendicular unit, on the ball face. -/
def ResponseShell (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop) (d j : X) : Prop :=
  ∃ y u s, rball Q e o y ∧ L y y d ∧ ap_value Q e o u u e ∧ ap_value Q e o u y o ∧
    CurvatureTensor Q e o false y y y y u u s ∧ IntrinsicSum Q j s o

/-- Normalize a nonzero perpendicular vector at an arbitrary point. -/
theorem thermal_normal (w : rw_marked Q e o f M D P) (y : X) :
    ∃ u, ap_value Q e o u u e ∧ ap_value Q e o u y o := by
  obtain ⟨v,a,vy,vv,na⟩ := normal_direction w y
  obtain ⟨p,star,pp⟩ := ro_diag w vv
  have rp := ad_axis w pp
  have np := fun z => na ((am_zero w pp).mpr (.inl z))
  obtain ⟨u,pu⟩ := divide_vector w rp np v
  obtain ⟨r,uy,_⟩ := ap_total w u y
  obtain ⟨_,pr,_⟩ := am_total w rp r
  have rz := ((am_zero w pr).mp (ap_unique w (ap_linear w uy pu pr) vy)).resolve_left np
  obtain ⟨q,uu,_⟩ := ap_total w u u
  obtain ⟨k,pq,_⟩ := am_total w rp q
  obtain ⟨_,pk,_⟩ := am_total w rp k
  have eq := ap_unique w (aq_second w (ap_linear w uu pu pq) star pu pk) vv
  have qe := (am_cancel w np pq (am_one_right w rp)).mpr ((am_cancel w np pk pp).mpr eq)
  exact ⟨u,ap_compat w uu am_refl am_refl qe,ap_compat w uy am_refl am_refl rz⟩

/-- Every perpendicular unit has the same tangent reading. Its mixed
    reading with the radial vector vanishes before taking curvature. -/
theorem thermal_transverse (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o false e y e y t) (th : am_mul Q e o t h e)
    (uu : ap_value Q e o u u e) (uy : ap_value Q e o u y o) :
    TangentPair Q e o false y y u u h ∧ TangentPair Q e o false y y u y o := by
  have nt := fun z => am_one_live w ((am_zero w th).mpr (.inl z))
  have rh := ad_axis w (am_reverse w th)
  obtain ⟨p,hu,_⟩ := am_total w rh u
  obtain ⟨_,tp,_⟩ := am_total w (ad_axis w th) p
  have tu := am_move w tp am_refl am_refl (am_rev (am_assoc w th hu am_one_left tp))
  have py := ap_linear w uy hu (am_zero_right w rh)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have tilt : Tilt Q e o false y y p p :=
    ⟨o,o,⟨o,py,(zero o).2⟩,am_zero_left,(zero p).2⟩
  have first : FirstResponse Q e o false y y u p :=
    (response_iff w).mpr ⟨fun hit => nt (hs_unique w base hit),t,p,base,tilt,tu⟩
  exact ⟨⟨p,first,ap_linear w uu hu (am_one_right w rh)⟩,p,first,py⟩

/-- The radial vector itself, without a unit rescaling, reads h² q. -/
theorem thermal_radial (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o false e y e y t) (th : am_mul Q e o t h e)
    (yy : ap_value Q e o y y q) (qt : IntrinsicSum Q q t e)
    (hh : am_mul Q e o h h c) (cq : am_mul Q e o c q r) :
    TangentPair Q e o false y y y y r := by
  have nt := fun z => am_one_live w ((am_zero w th).mpr (.inl z))
  obtain ⟨a,read⟩ := tangent_total w base nt y y
  obtain ⟨b,qq,_⟩ := am_total w yy.1 q
  obtain ⟨n,neg⟩ := hs_sign_total w false b
  have rt := ad_axis w th
  obtain ⟨k,tt,_⟩ := am_total w rt t
  obtain ⟨i,ka,_⟩ := am_total w (am_closed w tt rt) a
  obtain ⟨p,tq,_⟩ := am_total w rt q
  have left := tangent_formula w base read yy yy yy qq neg tt ka tq
  have right := ad_right w (an_group w) (an_swap w qt) tq qq am_one_left
  have iq := (an_group w).cancel (an_swap w left) (an_swap w (ro_back w right neg)) am_refl
  have kc := aq_quad w th th tt hh am_one_left
  have ar := am_assoc w (am_reverse w kc) (am_move w ka am_refl am_refl iq) am_one_left cq
  obtain ⟨v,first,vy⟩ := read
  exact ⟨v,first,ap_compat w vy am_refl am_refl ar⟩

/-- The connection variation determines the negative product of the two
    readings, in every transverse unit direction. -/
theorem thermal_section (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o false e y e y t) (th : am_mul Q e o t h e)
    (yy : ap_value Q e o y y q) (qt : IntrinsicSum Q q t e)
    (hh : am_mul Q e o h h c) (cq : am_mul Q e o c q r) (hr : am_mul Q e o h r j)
    (uu : ap_value Q e o u u e) (uy : ap_value Q e o u y o) :
    CurvatureTensor Q e o false y y y y u u s ↔ IntrinsicSum Q j s o := by
  have radial := thermal_radial w base th yy qt hh cq
  obtain ⟨transverse,mixed⟩ := thermal_transverse w base th uu uy
  have rh := aq_comm w hr (tangent_axis w radial)
  refine (tensor_bisection w radial transverse mixed).trans ⟨?_,?_⟩
  · rintro ⟨i,k,z,prod,norm,add,neg⟩
    have kz := (norm_zero w norm).mpr am_refl
    have zj := am_trans (am_rev ((rc_add_zero w kz).mp add))
      (am_congr w prod rh am_refl am_refl)
    exact (ag_rows w zj am_refl am_refl).mp neg
  intro neg
  exact ⟨j,o,j,rh,⟨o,am_star_zero,am_zero_left⟩,
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) j).2,neg⟩

/-- On matching diagonals the curvature test and the shell difference
    pick out one row. The partner point and the transverse unit may vary. -/
theorem thermal_curvature (w : rw_marked Q e o f M D P)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ht : am_mul Q e o h t e) (qt : IntrinsicSum Q q t e)
    (yy : ap_value Q e o y y q) (ly : L y y d) (ball : rball Q e o y)
    (er : IntrinsicSum Q e r h) (hq : am_mul Q e o h q r)
    (hh : am_mul Q e o h h c) (cr : am_mul Q e o c r j) :
    ∃ p, IntrinsicSum Q h p c ∧ am_mul Q e o h p j ∧
      (∀ z u, L z z d → ap_value Q e o u u e → ap_value Q e o u z o →
        TangentPair Q e o false z z z z p ∧ TangentPair Q e o false z z u u h ∧
        ∀ s, CurvatureTensor Q e o false z z z z u u s ↔ IntrinsicSum Q j s o) ∧
      ∀ b, ResponseShell Q e o L d b ↔ SameRow Q b j := by
  have rh := ad_axis w ht
  obtain ⟨p,hr,_⟩ := am_total w rh r
  obtain ⟨_,hp,_⟩ := am_total w rh p
  have hj := am_move w hp am_refl am_refl (am_rev (am_assoc w hh hr cr hp))
  have cq := am_compose w hh hq hr
  have th := am_reverse w ht
  have law : ∀ z u, L z z d → ap_value Q e o u u e → ap_value Q e o u z o →
      TangentPair Q e o false z z z z p ∧ TangentPair Q e o false z z u u h ∧
      ∀ s, CurvatureTensor Q e o false z z z z u u s ↔ IntrinsicSum Q j s o := by
    intro z u lz uu uz
    have zz := hs_single_diagonal w (.inr l') ⟨d,ly,lz⟩ yy
    have base := (shell_equations (p:=e) w zz).2.mpr (an_swap w qt)
    exact ⟨thermal_radial w base th zz qt hh cq,(thermal_transverse w base th uu uz).1,
      fun _ => thermal_section w base th zz qt hh cq hj uu uz⟩
  refine ⟨p,ag_distrib w er (am_one_right w rh) hr hh,hj,law,?_⟩
  intro b
  constructor
  · rintro ⟨z,u,s,_,lz,uu,uz,curve,bs⟩
    have js := ((law z u lz uu uz).2.2 s).mp curve
    exact (an_group w).cancel (an_swap w bs) (an_swap w js) am_refl
  intro bj
  obtain ⟨u,uu,uy⟩ := thermal_normal w y
  obtain ⟨s,js⟩ := (an_group w).reversible.onto j o
  have curve := ((law y u ly uu uy).2.2 s).mpr js
  exact ⟨y,u,s,ball,ly,uu,uy,curve,(ag_rows w (am_rev bj) am_refl am_refl).mp js⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Translation preserves strict comparison on the recovered axis. -/
theorem thermal_translate (w : rw_marked Q e o f M D P)
    (xy : IntrinsicSum Q x y z) (xt : IntrinsicSum Q x t u) :
    ro_less Q e o y t ↔ ro_less Q e o z u := by
  constructor
  · rintro ⟨d,pd,yd⟩
    obtain ⟨a,zd⟩ := (an_group w).reversible.toProbeSum.total z d
    have au := (an_group w).single (az_rotate w xy yd zd) xt
    exact ⟨d,pd,(ag_rows w am_refl am_refl au).mp zd⟩
  rintro ⟨d,pd,zd⟩
  obtain ⟨a,yd⟩ := (an_group w).reversible.toProbeSum.total y d
  have ab := (an_group w).cancel (az_rotate w xy yd zd) xt am_refl
  exact ⟨d,pd,(ag_rows w am_refl am_refl ab).mp yd⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j m q r t u x y : X}

/-- Read the output d as a point of the same relation. Its squared
    norm exceeds the input squared norm by at least one unit.
    Equality in that bound occurs exactly at the origin. -/
theorem thermal_radius_step (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x r) (er : IntrinsicSum Q e r h)
    (hh : am_mul Q e o h h c) (hc : am_mul Q e o h c d) :
    ∃ s g, ap_value Q e o d d s ∧ ro_less Q e o r s ∧
      IntrinsicSum Q h g s ∧ ro_real_square Q e o g ∧
      (SameRow Q g o ↔ SameRow Q x o) := by
  have nr := ro_diag w xx
  have ph := ro_rise w nr (ro_unit w) (an_swap w er)
  have pd := ro_times w ph (ro_times w ph ph hh) hc
  have one : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  obtain ⟨a,ea,na,az⟩ := product_loss w (ro_unit w).1 ph am_one_left hh er er nr nr (fun z => z)
  obtain ⟨b,eb,nb,bz⟩ := cube_loss w (ro_unit w).1 ph one ⟨c,hh,hc⟩ er nr
  have rh := ad_axis w hh
  obtain ⟨p,ha,_⟩ := am_total w rh a
  have hp := ag_distrib w ea (am_one_right w rh) ha hc
  have np := ro_product w ph.1 na ha
  have pz : SameRow Q p o ↔ SameRow Q r o :=
    ⟨fun z => az.mp (((am_zero w ha).mp z).resolve_left ph.2),
     fun z => (am_zero w ha).mpr (.inr (az.mpr z))⟩
  obtain ⟨s,dd,_⟩ := am_total w (am_star_axis w (ro_self w pd.1)) d
  have pair := norm_pair_axis w (p:=d) ⟨d,ro_self w pd.1,dd⟩
  obtain ⟨g,hg,ng,gz⟩ := product_loss w ph.1 pd (am_one_right w rh) dd hp eb np nb
    (fun z => bz.mpr (pz.mp z))
  obtain ⟨v,eg⟩ := (an_group w).reversible.toProbeSum.total e g
  have pv := ro_rise w ng (ro_unit w) (an_swap w eg)
  exact ⟨s,g,pair,⟨v,pv,az_rotate w (an_swap w er) eg hg⟩,
    hg,ng,gz.trans (pz.trans (ah_anisotropic w xx))⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Reassociate three successive additions when the right pair
    has already been evaluated. -/
theorem thermal_regroup (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b x) (bc : IntrinsicSum Q b c y) (ay : IntrinsicSum Q a y z) :
    IntrinsicSum Q x c z :=
  an_swap w (az_rotate w (an_swap w bc) (an_swap w ab) (an_swap w ay))

/-- All points in the open ball which have a diagonal in common
    with a compact input. No representative of a shell is preferred. -/
def MatchedRows (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (S : X → Prop) (u : X) : Prop :=
  rball Q e o u ∧ ∃ x i, S x ∧ K x x i ∧ L u u i

/-- Retain the inputs and read all cells of both matched tables once. -/
def RetainedRows (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (S : X → Prop) (a : X) : Prop :=
  S a ∨ (∃ x y, S x ∧ S y ∧ K x y a) ∨
    ∃ u v, MatchedRows Q e o K L S u ∧ MatchedRows Q e o K L S v ∧ L u v a

/-- Non-strict comparison by a nonnegative measured increment. -/
def RadialLe (Q : X → X → Prop) (e o x y : X) : Prop :=
  ∃ d, ro_real_square Q e o d ∧ IntrinsicSum Q x d y

theorem thermal_strict_weak (w : rw_marked Q e o f M D P)
    (lt : ro_less Q e o a b) (le : RadialLe Q e o b c) : ro_less Q e o a c := by
  obtain ⟨p,pp,ap⟩ := lt
  obtain ⟨q,nq,bq⟩ := le
  obtain ⟨r,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  exact ⟨r,ro_rise w nq pp (an_swap w pq),az_rotate w ap pq bq⟩

/-- When a sum of nonnegative increments returns to the initial row,
    the first increment vanishes. -/
theorem thermal_gap_vanishes (w : rw_marked Q e o f M D P)
    (xa : IntrinsicSum Q x a y) (na : ro_real_square Q e o a)
    (yz : RadialLe Q e o y z) (xz : SameRow Q x z) : SameRow Q a o := by
  rcases ro_cases w a with az|nz
  · exact az
  exact False.elim (ro_strict w (thermal_strict_weak w ⟨a,⟨na,nz⟩,xa⟩ yz) xz)

/-- An attained largest squared radius. Input rows may tie. -/
def RadiusPeak (Q : X → X → Prop) (e o : X) (S : X → Prop) (x r : X) : Prop :=
  S x ∧ ap_value Q e o x x r ∧
    ∀ y t, S y → ap_value Q e o y y t → RadialLe Q e o t r

theorem thermal_le_same (w : rw_marked Q e o f M D P)
    (xy : SameRow Q x y) : RadialLe Q e o x y :=
  ⟨o,ro_zero,(rc_add_zero w am_refl).mpr xy⟩

/-- Comparison of two actual compact diagonals by the radii of their inputs. -/
theorem thermal_diagonal_le (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (xx : ap_value Q e o x x r) (yy : ap_value Q e o y y s)
    (xi : K x x i) (yd : K y y d) (rs : RadialLe Q e o r s) :
    RadialLe Q e o i d ∧ (SameRow Q i d ↔ SameRow Q r s) := by
  obtain ⟨h,hx,hi⟩ := (hs_compact w).mp ((k' _ _ _).mp xi)
  obtain ⟨k,ky,kd⟩ := (hs_compact w).mp ((k' _ _ _).mp yd)
  have rh := (shell_equations (m:=o) w xx).1.mp hx
  have sk := (shell_equations (m:=o) w yy).1.mp ky
  obtain ⟨p,np,rp⟩ := rs
  have hp := an_swap w (az_rotate w (an_swap w rp) (an_swap w rh) (an_swap w sk))
  obtain ⟨g,ig,ng,gp⟩ := cube_loss w (compact_positive w hx).1
    (compact_positive w ky) hi kd hp np
  have zero : SameRow Q i d ↔ SameRow Q g o :=
    ⟨fun eq => thermal_gap_vanishes w ig ng (thermal_le_same w am_refl) eq,
     fun gz => (rc_add_zero w gz).mp ig⟩
  exact ⟨⟨g,ng,ig⟩,zero.trans (gp.trans
    ⟨fun pz => (rc_add_zero w pz).mp rp,
     fun eq => thermal_gap_vanishes w rp np (thermal_le_same w am_refl) eq⟩)⟩

theorem thermal_le_trans (w : rw_marked Q e o f M D P)
    (xy : RadialLe Q e o x y) (yz : RadialLe Q e o y z) : RadialLe Q e o x z := by
  obtain ⟨a,pa,xa⟩ := xy
  obtain ⟨b,pb,yb⟩ := yz
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨c,ro_add w pa pb ab,az_rotate w xa ab yb⟩

theorem thermal_le_scale (w : rw_marked Q e o f M D P)
    (pm : ro_real_square Q e o m) (xy : RadialLe Q e o x y)
    (mx : am_mul Q e o m x a) (my : am_mul Q e o m y b) : RadialLe Q e o a b := by
  obtain ⟨d,pd,xd⟩ := xy
  obtain ⟨t,md,_⟩ := am_total w (ad_axis w mx) d
  exact ⟨t,ro_product w pm pd md,ag_distrib w xd mx md my⟩

/-- Both faces obey the same test. A cell reaches the largest diagonal's
    squared radius precisely on a coincident pair at that diagonal.
    All ties therefore return a single output row. -/
theorem thermal_cell_peak (w : rw_marked Q e o f M D P)
    (cell : CellBound Q e o x y i j a b)
    (id' : RadialLe Q e o i d) (jd : RadialLe Q e o j d)
    (pd : ro_positive Q e o d) (dd : am_mul Q e o d d s)
    (aa : ap_value Q e o a a t) :
    RadialLe Q e o t s ∧
    (SameRow Q t s ↔ SameRow Q x y ∧ SameRow Q i d) ∧
    (SameRow Q t s ↔ SameRow Q a d) := by
  obtain ⟨pi,pj,star,diag,r,u,g,ij,ab,ug,ng,gz⟩ := cell
  have tu := ap_unique w aa (norm_pair_axis w ⟨b,star,ab⟩)
  have rd := am_star_axis w (ro_self w pd.1)
  obtain ⟨p,di,_⟩ := am_total w rd i
  have rp := thermal_le_scale w pi.1 jd ij (aq_comm w di (ad_axis w ij))
  have ps := thermal_le_scale w pd.1 id' di dd
  have rs := thermal_le_trans w rp ps
  have ds := norm_pair_axis w (p:=d) ⟨d,ro_self w pd.1,dd⟩
  have equal : SameRow Q t s → SameRow Q x y ∧ SameRow Q i d := by
    intro ts
    have us := am_trans (am_rev tu) ts
    have go := thermal_gap_vanishes w ug ng rs us
    have ur := (rc_add_zero w go).mp ug
    have sr := am_trans (am_rev us) ur
    obtain ⟨q,nq,rq⟩ := rp
    have qo := thermal_gap_vanishes w rq nq ps (am_rev sr)
    have sp := am_trans sr ((rc_add_zero w qo).mp rq)
    exact ⟨gz.mp go,(am_cancel w pd.2 di dd).mpr (am_rev sp)⟩
  have back : SameRow Q a d → SameRow Q t s :=
    fun ad => ap_unique w (ap_compat w aa ad ad am_refl) ds
  have hit : SameRow Q x y ∧ SameRow Q i d → SameRow Q a d :=
    fun h => am_trans (diag h.1) h.2
  exact ⟨thermal_le_trans w (thermal_le_same w tu)
    (thermal_le_trans w ⟨g,ng,ug⟩ rs),⟨equal,fun h => back (hit h)⟩,
    ⟨fun ts => hit (equal ts),back⟩⟩

/-- Both collections of cells have the same largest output. Distinct
    input rows are strictly below it, even if their readings coincide. -/
theorem thermal_paired_cells (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (peak : RadiusPeak Q e o U' x r)
    (xd : K x x d) (pd : ro_positive Q e o d) (dd : am_mul Q e o d d s) :
    ∀ u v a t, ((U' u ∧ U' v ∧ K u v a) ∨
      (MatchedRows Q e o K L U' u ∧ MatchedRows Q e o K L U' v ∧ L u v a)) →
      ap_value Q e o a a t →
      RadialLe Q e o t s ∧ (SameRow Q t s ↔ SameRow Q a d) ∧
      (SameRow Q t s → SameRow Q u v) := by
  have bound : ∀ y i, U' y → K y y i → RadialLe Q e o i d := by
    intro y i sy yi
    obtain ⟨b,yy,_⟩ := ap_total w y y
    exact (thermal_diagonal_le w k' yy peak.2.1 yi xd (peak.2.2 y b sy yy)).1
  have applyCell : ∀ {u v i j a b t}, CellBound Q e o u v i j a b →
      RadialLe Q e o i d → RadialLe Q e o j d → ap_value Q e o a a t →
      RadialLe Q e o t s ∧ (SameRow Q t s ↔ SameRow Q a d) ∧
      (SameRow Q t s → SameRow Q u v) := by
    intro u v i j a b t cell hi hj aa
    obtain ⟨le,eq,ad⟩ := thermal_cell_peak w cell hi hj pd dd aa
    exact ⟨le,ad,fun ts => (eq.mp ts).1⟩
  intro u v a t uv aa
  rcases uv with ⟨su,sv,hit⟩|⟨⟨bu,y,i,sy,yi,ui⟩,⟨bv,z,j,sz,zj,vj⟩,hit⟩
  · obtain ⟨i,ui,_⟩ := (compact_entries w k').2.2 u
    obtain ⟨j,vj,_⟩ := (compact_entries w k').2.2 v
    obtain ⟨b,vu,_⟩ := (ac_total w v u).1
    exact applyCell (compact_cells w k' ui vj hit ((k' _ _ _).mpr vu))
      (bound u i su ui) (bound v j sv vj) aa
  obtain ⟨b,vu,_⟩ := (ac_total w v u).2
  exact applyCell (partner_cells w l' bu bv ui vj hit ((l' _ _ _).mpr vu))
    (bound y i sy yi) (bound z j sz zj) aa

theorem thermal_le_lt (w : rw_marked Q e o f M D P)
    (xy : RadialLe Q e o x y) (yz : ro_less Q e o y z) : ro_less Q e o x z := by
  obtain ⟨a,pa,xa⟩ := xy
  obtain ⟨b,pb,yb⟩ := yz
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨c,ro_rise w pa pb ab,az_rotate w xa ab yb⟩

/-- Non-strict order from a strict comparison. -/
theorem thermal_weak (xy : ro_less Q e o x y) : RadialLe Q e o x y := by
  obtain ⟨d,pd,xd⟩ := xy
  exact ⟨d,pd.1,xd⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j m q r t u x y : X}

/-- The shell difference is characterized equally by the cubic diagonal
    and by the measured quadrance after multiplication by the determinant.
    No division by the radius occurs, so the origin is included. -/
theorem thermal_balance (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x r) (base : IntrinsicSum Q e r h)
    (hh : am_mul Q e o h h c) (hc : am_mul Q e o h c d)
    (hq : am_mul Q e o h q r) (dm : am_mul Q e o d m e) :
    ∃ j, am_mul Q e o c r j ∧ IntrinsicSum Q c j d ∧
      am_mul Q e o d q j ∧ am_mul Q e o m j q ∧
      ro_real_square Q e o j ∧ ro_less Q e o j d ∧
      (SameRow Q j o ↔ SameRow Q x o) ∧
      ∀ u, (IntrinsicSum Q c u d ↔ SameRow Q u j) ∧
        (am_mul Q e o m u q ↔ SameRow Q u j) := by
  have ph := ro_rise w (ro_diag w xx) (ro_unit w) (an_swap w base)
  have pc := ro_times w ph ph hh
  have pm := inverse_positive w (ro_times w ph pc hc) dm
  have rc := am_closed w hh (ad_axis w hh)
  obtain ⟨j,cr,_⟩ := am_total w rc r
  have ch := aq_comm w hc rc
  have cj := ag_distrib w base (am_one_right w rc) cr ch
  have dq := am_compose w ch hq cr
  obtain ⟨a,ma,_⟩ := am_total w (ad_axis w (am_reverse w dm)) j
  have mj := am_move w ma am_refl am_refl (am_rev
    (am_assoc w (am_reverse w dm) dq am_one_left ma))
  refine ⟨j,cr,cj,dq,mj,ro_product w pc.1 (ro_diag w xx) cr,⟨c,pc,an_swap w cj⟩,?_,?_⟩
  · exact (am_zero w cr).trans (Iff.trans
      ⟨fun z => z.resolve_left pc.2, Or.inr⟩ (ah_anisotropic w xx))
  intro u
  exact ⟨⟨fun cu => (an_group w).cancel cu cj am_refl,
            fun uj => (ag_rows w am_refl uj am_refl).mpr cj⟩,
         ⟨fun mu => (am_cancel w pm.2 mu mj).mpr am_refl,
            fun uj => am_move w mj am_refl (am_rev uj) am_refl⟩⟩

/-- Realize the compact quadrance as a squared radius on the open ball.
    The partner there has exactly the original diagonal, measured also
    by its forward determinant. No identification of point names is used. -/
theorem thermal_partner (w : rw_marked Q e o f M D P)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (sq : ro_real_square Q e o q) (pt : ro_positive Q e o t)
    (qt : IntrinsicSum Q q t e) (tm : hs_cube Q e o t m) (dm : am_mul Q e o d m e) :
    ∃ y, rball Q e o y ∧ ap_value Q e o y y q ∧ hs_pair Q e o false e y e y t ∧
      L y y d ∧ PlaneDet Q e o f (ChartMetric Q e o false y y) d := by
  obtain ⟨y,star,yy⟩ := sq
  have pair := norm_pair_axis w (p:=y) (n:=q) ⟨y,star,yy⟩
  have minus := (shell_equations (p:=e) w pair).2.mpr (an_swap w qt)
  have md := am_reverse w dm
  exact ⟨y,(hs_ball w minus).mpr pt,pair,minus,
    (l' _ _ _).mpr ((hs_partner w).mpr ⟨t,m,minus,tm,.inr md⟩),
    (metric_det w minus tm).mpr md⟩

/-- If x is the actual compact output at a, its squared norm r is
    at least one, with equality precisely on the origin row of a. -/
theorem thermal_output (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (aa : K a a x) (xx : ap_value Q e o x x r) :
    ∃ v, IntrinsicSum Q e v r ∧ ro_real_square Q e o v ∧
      (SameRow Q v o ↔ SameRow Q a o) := by
  obtain ⟨h,plus,hx⟩ := (hs_compact w).mp ((k' _ _ _).mp aa)
  obtain ⟨s,pair,_⟩ := ap_total w a a
  have es := (shell_equations (m:=o) w pair).1.mp plus
  have ph := compact_positive w plus
  have px := cube_positive w hx ph
  have one : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  obtain ⟨b,eb,nb,bz⟩ := cube_loss w (ro_unit w).1 ph one hx es (ro_diag w pair)
  obtain ⟨u,xu,_⟩ := am_total w (cube_input w hx).2 x
  have norm := norm_pair_axis w (p:=x) ⟨x,ro_self w px.1,xu⟩
  have xr := am_move w xu am_refl am_refl (ap_unique w norm xx)
  obtain ⟨v,ev,nv,vz⟩ := product_loss w (ro_unit w).1 px am_one_left xr eb eb nb nb (fun z => z)
  exact ⟨v,ev,nv,vz.trans (bz.trans (ah_anisotropic w pair))⟩

/-- The same excess over one controls q − t and J − h². Multiplying
    by any positive recovered scalar keeps the equality case. -/
theorem thermal_excess (w : rw_marked Q e o f M D P)
    (pb : ro_positive Q e o b) (br : am_mul Q e o b r j)
    (ev : IntrinsicSum Q e u r) (nv : ro_real_square Q e o u)
    (vz : SameRow Q u o ↔ SameRow Q a o) :
    (∃ i, IntrinsicSum Q b i j ∧ ro_real_square Q e o i) ∧
      (SameRow Q b j ↔ SameRow Q a o) := by
  obtain ⟨i,bi,_⟩ := am_total w (ad_axis w br) u
  have add := ag_distrib w ev (am_one_right w (ad_axis w br)) bi br
  refine ⟨⟨i,add,ro_product w pb.1 nv bi⟩,?_,?_⟩
  · intro eq
    have iz := (an_group w).cancel add
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).2 (am_rev eq)
    exact vz.mp (((am_zero w bi).mp iz).resolve_left pb.2)
  intro az
  exact (rc_add_zero w ((am_zero w bi).mpr (.inr (vz.mpr az)))).mp add

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

/-- Start at any actual compact entry. The matched response of the
    other face determines the same shell, including the case J=0. -/
theorem thermal_reading (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (compact : K x x d) :
    ∃ r h c q t m j y,
      ap_value Q e o x x r ∧ IntrinsicSum Q e r h ∧
      am_mul Q e o h h c ∧ am_mul Q e o h c d ∧ K x x d ∧
      hs_read Q e o true e x e o q t ∧ IntrinsicSum Q q t e ∧
      am_mul Q e o h t e ∧ hs_cube Q e o t m ∧
      PlaneDet Q e o f (ChartMetric Q e o true x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o true x x) m ∧
      ro_positive Q e o m ∧ am_mul Q e o d m e ∧
      rball Q e o y ∧ ap_value Q e o y y q ∧ hs_pair Q e o false e y e y t ∧
      L y y d ∧ PlaneDet Q e o f (ChartMetric Q e o false y y) d ∧
      am_mul Q e o c r j ∧ IntrinsicSum Q c j d ∧
      am_mul Q e o d q j ∧ am_mul Q e o m j q ∧
      ro_real_square Q e o j ∧ ro_less Q e o j d ∧
      (SameRow Q j o ↔ SameRow Q x o) ∧
      (∀ u, (IntrinsicSum Q c u d ↔ SameRow Q u j) ∧
        (am_mul Q e o m u q ↔ SameRow Q u j)) ∧
      (∃ s g, ap_value Q e o d d s ∧ ro_less Q e o r s ∧
        IntrinsicSum Q h g s ∧ ro_real_square Q e o g ∧
        (SameRow Q g o ↔ SameRow Q x o)) ∧
      (∃ p, IntrinsicSum Q h p c ∧ am_mul Q e o h p j ∧
        (∀ z u, L z z d → ap_value Q e o u u e → ap_value Q e o u z o →
          TangentPair Q e o false z z z z p ∧ TangentPair Q e o false z z u u h ∧
          ∀ s, CurvatureTensor Q e o false z z z z u u s ↔ IntrinsicSum Q j s o) ∧
        ∀ b, ResponseShell Q e o L d b ↔ SameRow Q b j) ∧
      ∀ a, K a a x →
        ((∃ i, IntrinsicSum Q t i q ∧ ro_real_square Q e o i) ∧
          (SameRow Q t q ↔ SameRow Q a o)) ∧
        ((∃ i, IntrinsicSum Q c i j ∧ ro_real_square Q e o i) ∧
          (SameRow Q c j ↔ SameRow Q a o)) := by
  obtain ⟨q,t,read⟩ := radial_exists (x:=x) (sign:=true) w
    (fun hit => (compact_positive w hit).2 am_refl)
  obtain ⟨h,plus,hd⟩ := (hs_compact w).mp ((k' _ _ _).mp compact)
  obtain ⟨r,xx,_⟩ := ap_total w x x
  have base := (shell_equations (m:=o) w xx).1.mp plus
  have ph := compact_positive w plus
  obtain ⟨_,qt,ht,hq⟩ := (zonal_coordinate (sign:=true) w xx am_refl base).mp read
  have rq := az_diff_axis w (ad_axis w (am_reverse w ht)) am_unit (an_swap w qt)
  have sq := ro_quot w ph.1 (ro_diag w xx) ph.2 (aq_comm w hq rq)
  obtain ⟨m,tm,_⟩ := denominator_cube w (ad_axis w (am_reverse w ht))
  have dm := zonal_cube_inverse w ht hd tm
  have pm := inverse_positive w (cube_positive w hd ph) dm
  obtain ⟨y,ball,yy,minus,partner,area⟩ := thermal_partner w l' sq
    (inverse_positive w ph ht) qt tm dm
  obtain ⟨c,hh,hc⟩ := hd
  obtain ⟨j,cr,cj,dq,mj,nj,lt,zero,uniq⟩ := thermal_balance w xx base hh hc hq dm
  refine ⟨r,h,c,q,t,m,j,y,xx,base,hh,hc,compact,read,qt,ht,tm,
    (zonal_metric_iff w read).mpr tm,(zonal_response_iff w read).mpr tm,
    pm,dm,ball,yy,minus,partner,area,cr,cj,dq,mj,nj,lt,zero,uniq,
    thermal_radius_step w xx base hh hc,
    thermal_curvature w l' ht qt yy partner ball base hq hh cr,?_⟩
  intro a aa
  obtain ⟨v,ev,nv,vz⟩ := thermal_output w k' aa xx
  obtain ⟨b,tb,_⟩ := am_total w (ad_axis w (am_reverse w ht)) r
  have tr := am_move w tb am_refl am_refl (am_rev
    (am_assoc w (am_reverse w ht) hq am_one_left tb))
  exact ⟨thermal_excess w (inverse_positive w ph ht) tr ev nv vz,
    thermal_excess w (ro_times w ph ph hh) cr ev nv vz⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The diagonal of every input also occurs on the partner side. -/
theorem thermal_matched_row (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (sx : U' x) (xd : K x x d) :
    ∃ u, MatchedRows Q e o K L U' u ∧ L u u d := by
  obtain ⟨_,_,_,_,_,_,_,u,_,_,_,_,_,_,_,_,_,_,_,_,_,ball,_,_,hit,_⟩ :=
    thermal_reading w k' l' xd
  exact ⟨u,⟨ball,x,d,sx,xd,hit⟩,hit⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
