import RHShellScale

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
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Moving both reciprocal labels by the scale c amounts to moving the
    inputs by c in the reverse direction. This includes the zero convention. -/
theorem raw_recip_scale (w : rw_marked Q e o f M D P)
    (nc : ¬ SameRow Q c o) (ub : ac_recip Q e o u b) (vq : ac_recip Q e o v q)
    (cb : am_mul Q e o c b q) : am_mul Q e o c v u := by
  rcases ub with ⟨uo,bo⟩|ub
  · have vo := (ac_recip_zero w vq).mp ((am_zero w cb).mpr (.inr bo))
    exact am_move w (am_zero_right w (ad_axis w cb)) am_refl (am_rev vo) (am_rev uo)
  rcases vq with ⟨_,qo⟩|vq
  · have bo := ((am_zero w cb).mp qo).resolve_left nc
    exact False.elim (am_one_live w ((am_zero w ub).mpr (.inr bo)))
  have qu := am_compose w cb (am_reverse w ub) (am_one_right w (ad_axis w cb))
  exact aq_quad w (am_reverse w vq) (am_one_right w (ad_axis w ub))
    qu (am_one_right w (ad_axis w vq)) am_one_left

/-- If r is the squared radius, then the product of the two signed
    form diagonals and r² add to the unit. The point may lie outside the ball. -/
theorem raw_product (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x r)
    (plus : hs_pair Q e o true e x e x d) (minus : hs_pair Q e o false e x e x m)
    (dm : am_mul Q e o d m i) (rr : am_mul Q e o r r t) : IntrinsicSum Q i t e := by
  obtain ⟨pos,neg⟩ := shell_equations (p:=d) (m:=m) w xx
  have mr := neg.mp minus
  have rm := hs_axis w minus
  obtain ⟨z,mz,_⟩ := am_total w rm r
  have mi := ag_distrib w (pos.mp plus) (am_one_right w rm) mz (aq_comm w dm rm)
  have zr := ag_distrib w mr (aq_comm w mz xx.1) rr (am_one_right w xx.1)
  exact defect_assoc w mi zr mr

/-- Equal signed products recover the same squared radius. Both radii
    are nonnegative by the recovered pairing, even beyond the unit sphere. -/
theorem raw_radius (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x r) (yy : ap_value Q e o y y s)
    (dx : hs_pair Q e o true e x e x d) (mx : hs_pair Q e o false e x e x m)
    (hy : hs_pair Q e o true e y e y h) (ny : hs_pair Q e o false e y e y n)
    (dm : am_mul Q e o d m i) (hn : am_mul Q e o h n j) (ij : SameRow Q i j) :
    SameRow Q r s := by
  obtain ⟨t,rr,_⟩ := am_total w xx.1 r
  obtain ⟨u,ss,_⟩ := am_total w yy.1 s
  have it := raw_product w xx dx mx dm rr
  have ju := raw_product w yy hy ny hn ss
  have tu := (an_group w).cancel ((ag_rows w ij am_refl am_refl).mp it) ju am_refl
  rcases rr_square_split w (am_move w rr am_refl am_refl tu) ss with same|neg
  · exact same
  have zero := ro_proper w (ro_diag w xx) (ro_diag w yy) neg
  exact am_trans zero.1 (am_rev zero.2)

/-- A common scale preserves the product of the two cubes before the
    reciprocal. Injectivity on real scalars reduces it to the form product. -/
theorem raw_cube_match (w : rw_marked Q e o f M D P)
    (dx : hs_pair Q e o true e x e x d) (mx : hs_pair Q e o false e x e x m)
    (hy : hs_pair Q e o true e y e y h) (ny : hs_pair Q e o false e y e y n)
    (da : hs_cube Q e o d a) (mu : hs_cube Q e o m u)
    (hp : hs_cube Q e o h p) (nv : hs_cube Q e o n v)
    (ca : am_mul Q e o c a p) (cv : am_mul Q e o c v u) :
    SameRow Q a p := by
  have ra := (cube_input w da).2
  obtain ⟨z,au,_⟩ := am_total w ra u
  have pv := aq_quad w (am_one_right w ra) cv (aq_comm w ca ra) am_one_left au
  obtain ⟨i,dm,_⟩ := am_total w (hs_axis w dx) m
  obtain ⟨j,hn,_⟩ := am_total w (hs_axis w hy) n
  have ij := hs_real_cube w
    (ac_star_product w (hs_adjoint w dx dx) (hs_adjoint w mx mx) dm dm)
    (ac_star_product w (hs_adjoint w hy hy) (hs_adjoint w ny ny) hn hn)
    (hs_cube_product w da mu dm au) (hs_cube_product w hp nv hn pv)
  obtain ⟨r,xx,_⟩ := ap_total w x x
  obtain ⟨s,yy,_⟩ := ap_total w y y
  have rs := raw_radius w xx yy dx mx hy ny dm hn ij
  have er := (shell_equations (p:=d) (m:=m) w xx).1.mp dx
  have es := (shell_equations (p:=h) (m:=n) w yy).1.mp hy
  have dh := (an_group w).single ((ag_rows w am_refl rs am_refl).mp er) es
  obtain ⟨_,dd,d3⟩ := da
  obtain ⟨_,hh,h3⟩ := hp
  exact am_congr w d3 h3 dh (am_congr w dd hh dh dh)

/-- One pair of raw diagonal readings at one point fixes the common
    scale even if the target point changes. Neither point is restricted to
    the ball and the scale is not assumed positive or nonzero. -/
theorem raw_scale (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ka : K x x a) (lb : L x x b) (kp : K y y p) (lq : L y y q)
    (ca : am_mul Q e o c a p) (cb : am_mul Q e o c b q) :
    c = e ∧ a = p ∧ b = q := by
  obtain ⟨d,dx,da⟩ := (hs_compact w).mp ((k' _ _ _).mp ka)
  obtain ⟨h,hy,hp⟩ := (hs_compact w).mp ((k' _ _ _).mp kp)
  obtain ⟨m,u,mx,mu,ub⟩ := (hs_partner w).mp ((l' _ _ _).mp lb)
  obtain ⟨n,v,ny,nv,vq⟩ := (hs_partner w).mp ((l' _ _ _).mp lq)
  have np := (cube_positive w hp (compact_positive w hy)).2
  have nc : ¬ SameRow Q c o := fun z => np ((am_zero w ca).mpr (.inl z))
  have cv := raw_recip_scale w nc ub vq cb
  have ap := raw_cube_match w dx mx hy ny da mu hp nv ca cv
  have ra := (cube_input w da).2
  have na := (cube_positive w da (compact_positive w dx)).2
  have ce := (am_cancel w na (aq_comm w ca ra) (am_one_right w ra)).mpr (am_rev ap)
  exact ⟨pin (.inl rfl) ce,pin (rw_exact pin (cube_input w hp).2) ap,
    pin (rw_exact pin ((partner_entries w l').1 _ _ _ lq))
      (am_congr w am_one_left cb (am_rev ce) am_refl)⟩

#print axioms raw_recip_scale
#print axioms raw_product
#print axioms raw_radius
#print axioms raw_cube_match
#print axioms raw_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
