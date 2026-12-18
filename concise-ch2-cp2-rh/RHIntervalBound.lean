import RHIntervalFocus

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

variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- The two foci are ±2d, with d the positive square root of n.
    Lengths are measured directly on s and divided by the distance
    between the foci. This definition does not use the two roots. -/
def IntervalReading (Q : X → X → Prop) (e o n s l : X) :=
  ∃ d b c A B h k t, ro_positive Q e o d ∧ am_mul Q e o d d n ∧
    IntrinsicSum Q d d b ∧ IntrinsicSum Q b b c ∧
    IntrinsicSum Q s b A ∧ IntrinsicSum Q b B s ∧
    AxisLength Q e o A h ∧ AxisLength Q e o B k ∧
    IntrinsicSum Q h k t ∧ am_mul Q e o l c t

theorem interval_double_live (w : rw_marked Q e o f M D P)
    (nd : ¬ SameRow Q d o) (db : IntrinsicSum Q d d b) : ¬ SameRow Q b o :=
  fun bo => nd (ri_half_unique w db ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1 bo)

theorem interval_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : IntervalReading Q e o n s l) (right : IntervalReading Q e o n s m) : l = m := by
  obtain ⟨d,b,c,A,B,h,k,t,pd,dd,db,bc,sa,bs,ha,kb,hk,lc⟩ := left
  obtain ⟨D,E,F,G,H,I,J,T,pD,DD,DE,EF,sg,hs,ig,jh,ij,mf⟩ := right
  have group := an_group w
  have dD := (rr_square_split w dd DD).resolve_right (fun z => pd.2 (ro_proper w pd.1 pD.1 z).1)
  have bE := group.single ((ag_rows w dD dD am_refl).mp db) DE
  have cF := group.single ((ag_rows w bE bE am_refl).mp bc) EF
  have aG := group.single ((ag_rows w am_refl bE am_refl).mp sa) sg
  have bH := group.cancel ((ag_rows w bE am_refl am_refl).mp bs) hs am_refl
  have hi := axis_length_unique w (x:=G) (a:=h) (by
    obtain ⟨ph,z,⟨p,ap,az⟩,hh⟩ := ha
    exact ⟨ph,z,⟨p,am_star_move w ap aG am_refl,am_move w az aG am_refl am_refl⟩,hh⟩) ig
  have kj := axis_length_unique w (x:=H) (a:=k) (by
    obtain ⟨pk,z,⟨p,bp,bz⟩,kk⟩ := kb
    exact ⟨pk,z,⟨p,am_star_move w bp bH am_refl,am_move w bz bH am_refl am_refl⟩,kk⟩) jh
  have tT := group.single ((ag_rows w hi kj am_refl).mp hk) ij
  have rb := an_sum_axis w (ad_axis w dd) (ad_axis w dd) db
  have rc := an_sum_axis w rb rb bc
  have nc := interval_double_live w (interval_double_live w pd.2 db) bc
  exact pin (rw_exact pin (ad_axis w mf)) ((am_cancel w nc (aq_comm w lc rc)
    (aq_comm w (am_move w mf am_refl (am_rev cF) (am_rev tT)) rc)).mpr am_refl)

/-- Equality in the length bound amounts to equality of the two radii,
    equivalently that v is the adjoint of u. -/
theorem interval_radius (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (pr : ro_positive Q e o r)
    (dd : am_mul Q e o d d n) (rr : am_mul Q e o r r i)
    (nu : NormAt Q e o u i) (uv : am_mul Q e o u v n) :
    SameRow Q r d ↔ am_star Q e o u v := by
  obtain ⟨p,up,ui⟩ := nu
  have np := aq_live w dd pd.2 pd.2
  have un := fun z => np ((am_zero w uv).mpr (.inl z))
  constructor
  · intro h
    exact am_star_move w up am_refl ((am_cancel w un ui uv).mpr (am_congr w rr dd h h))
  intro h
  have eq := am_congr w ui uv am_refl (am_star_congr w up h am_refl)
  exact (rr_square_split w (am_move w rr am_refl am_refl eq) dd).resolve_right
    (fun neg => pr.2 (ro_proper w pr.1 pd.1 neg).1)

/-- Construct l from (2dr)l = r²+n. Its excess g over one satisfies
    (2dr)g = (r-d)², including r=d. -/
theorem interval_ratio (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pd : ro_positive Q e o d) (pr : ro_positive Q e o r)
    (dd : am_mul Q e o d d n) (rr : am_mul Q e o r r i)
    (db : IntrinsicSum Q d d b) (sm : IntrinsicSum Q i n a) :
    ∃ c l, am_mul Q e o b r c ∧ am_mul Q e o l c a ∧
      (∃ g, IntrinsicSum Q e g l ∧ ro_real_square Q e o g) ∧
      (l = e ↔ SameRow Q r d) := by
  have group := an_group w
  have rd := ad_axis w dd
  have ra := ad_axis w rr
  have rb := an_sum_axis w rd rd db
  have pa := an_sum_axis w (am_closed w rr ra) (am_closed w dd rd) sm
  obtain ⟨c,br,_⟩ := am_total w rb r
  have pc := ro_product w (ro_add w pd.1 pd.1 db) pr.1 br
  have nc := aq_live w br (interval_double_live w pd.2 db) pr.2
  obtain ⟨l,lc⟩ := ap_divide w (am_closed w br ra) pa nc
  obtain ⟨k,dr,_⟩ := am_total w rd r
  obtain ⟨_,z,diff,zz,zero⟩ := plane_distance w r d
  have sd := ro_self w pd.1
  have sr := ro_self w pr.1
  have cz := plane_gap w (hs_pair_product w sr rr) (hs_pair_product w sd dd) diff zz
    (hs_pair_product w sd (aq_comm w dr ra)) (hs_pair_product w sr dr)
    sm (ad_right w group db dr dr br)
  obtain ⟨g,eg⟩ := group.reversible.onto e l
  obtain ⟨_,gc',_⟩ := am_total w (az_diff_axis w am_unit (ad_axis w lc) eg) c
  have gc := am_move w gc' am_refl am_refl (group.cancel (ad_right w group eg am_one_left gc' lc) cz am_refl)
  refine ⟨c,l,br,lc,⟨g,eg,ro_quot w pc (ro_diag w zz) nc gc⟩,?_,?_⟩
  · intro eq
    exact zero.mp ((am_zero w gc).mpr (.inl
      (group.cancel eg (group.reversible.toProbeSum.zero (ra_origin w) e).2
        (by cases eq; exact am_refl))))
  intro h
  have go := ((am_zero w gc).mp (zero.mpr h)).resolve_right nc
  exact pin (rw_exact pin am_unit) (am_rev ((rc_add_zero w go).mp eg))

#print axioms IntervalReading
#print axioms interval_double_live
#print axioms interval_unique
#print axioms interval_radius
#print axioms interval_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
