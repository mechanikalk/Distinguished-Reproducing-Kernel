import RHReflection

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
variable {sign : Bool} {A B C E F G U V W Z N : X × X}
variable {R S : (X × X) → (X × X) → Prop}


/-- A positive normalizing scalar exists before separating axial names.
    Its square is the inverse of the positive diagonal. -/
theorem moving_scale (w : rw_marked Q e o f M D P) (pd : ro_positive Q e o d) :
    ∃ i m, ro_positive Q e o i ∧ am_mul Q e o i i m ∧ am_mul Q e o m d e := by
  obtain ⟨m,_,nm,_,_,md,_⟩ := am_inverse w (am_star_axis w (ro_self w pd.1)) pd.2
  obtain ⟨u,star,sq⟩ := ro_quot w pd.1 (ro_unit w).1 pd.2 md
  obtain ⟨v,rv,vv⟩ := rr_root w (ad_axis w sq)
  obtain ⟨i,t,vi⟩ := scalar_norm w rv
  have mag : NormAt Q e o v i := ⟨t,vi⟩
  have ii := norm_mul w mag mag vv (show NormAt Q e o u m from ⟨u,star,sq⟩)
  exact ⟨i,m,⟨rr_norm w vi.1 vi.2,fun h => nm ((am_zero w ii).mpr (.inl h))⟩,ii,md⟩

/-- With P = (1,0) and V = i (1,x) of unit signed norm, the sum
    N = P + V has half norm 1+i. Reflection in its line exchanges P
    and V even when x is the origin. -/
theorem moving_swap (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d) :
    ∃ R i, hs_defined Q e R ∧ hs_preserves Q e o sign R ∧
      (∀ A B, R A B → R B A) ∧ ro_positive Q e o i ∧ ChartLift Q e o R o x i := by
  obtain ⟨i,m,pi,ii,md⟩ := moving_scale w pd
  have ri := ad_axis w ii
  have fixed := ro_self w pi.1
  have ie := am_one_right w ri
  obtain ⟨y,ix,_⟩ := am_total w ri x
  obtain ⟨u,id',_⟩ := am_total w ri d
  obtain ⟨_,iu,_⟩ := am_total w ri u
  have iu' := am_move w iu am_refl am_refl (am_rev (am_assoc w ii id' md iu))
  have vv := hs_first w (hs_second w base fixed ie ix id') ie ix iu'
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have zz : hs_sign Q o sign o o := by
    cases sign with
    | true => exact am_refl
    | false => exact (zero o).1
  have pp : hs_form Q e o sign (e,o) (e,o) e :=
    ⟨e,e,o,o,am_star_one,am_one_left,ap_zero w o,zz,(zero e).2⟩
  have pv : hs_form Q e o sign (e,o) (i,y) i :=
    ⟨i,i,o,o,fixed,am_one_left,ap_zero w y,zz,(zero i).2⟩
  have vp : hs_form Q e o sign (i,y) (e,o) i := hs_swap w pv fixed
  obtain ⟨b,rb,ei,_⟩ := ah_sum w am_unit ri
  have pb := ro_rise w (ro_unit w).1 pi ei
  have oy := (zero y).1
  have pn := hs_add_right w (W:=(b,y)) pp pv ei oy ei
  have vn := hs_add_right w (W:=(b,y)) (V:=(i,y)) vp vv ei oy (an_swap w ei)
  obtain ⟨n,bb⟩ := (an_group w).reversible.toProbeSum.total b b
  have nn : hs_form Q e o sign (b,y) (b,y) n := hs_add w pn vn ei oy bb
  have hit : LineReflection Q e o sign (b,y) b (e,o) (i,y) :=
    ⟨e,b,(b,y),pn,am_one_left,⟨am_one_left,am_one_left⟩,ei,oy⟩
  exact ⟨_,i,reflect_total w nn rb pb.2,reflect_preserves w nn bb (ro_self w pb.1),
    fun _ _ => reflect_symm w nn bb,pi,pi.2,(i,y),hit,ie,ix⟩

theorem moving_lift (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d) :
    ∃ R i, hs_defined Q e R ∧ hs_preserves Q e o sign R ∧ ChartLift Q e o R o x i := by
  obtain ⟨R,i,all,law,_,_,hit⟩ := moving_swap w base pd
  exact ⟨R,i,all,law,hit⟩

/-- A symmetric homogeneous motion inverts the chart factor on return. -/
theorem moving_reverse (w : rw_marked Q e o f M D P)
    (all : hs_defined Q e R) (law : hs_preserves Q e o sign R)
    (swap : ∀ A B, R A B → R B A) (hit : ChartLift Q e o R x y i) :
    ∃ j, ChartLift Q e o R y x j ∧ am_mul Q e o i j e := by
  obtain ⟨ni,A,g,s⟩ := hit
  obtain ⟨j,rj,nj,_,ij,ji,_⟩ := am_inverse w (ad_axis w s.1) ni
  have back {a b : X} (ia : am_mul Q e o i a b) : am_mul Q e o j b a := by
    obtain ⟨_,jb,_⟩ := am_total w rj b
    exact am_move w jb am_refl am_refl (am_rev (am_assoc w ji ia am_one_left jb))
  have pull : hs_smul Q e o j A (e,y) := ⟨back s.1,back s.2⟩
  obtain ⟨B,h⟩ := all (e,y) am_unit
  have mapped := (hs_preserving_rigid w law all).2.2.2 _ _ _ _ j j
    (am_closed w s.1 am_unit) (swap _ _ g) h am_refl pull
  exact ⟨j,⟨nj,B,h,mapped⟩,ij⟩

theorem moving_between (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (yy : hs_pair Q e o sign e y e y c) (pc : ro_positive Q e o c) :
    ∃ R i, hs_defined Q e R ∧ hs_preserves Q e o sign R ∧ ChartLift Q e o R x y i := by
  obtain ⟨R,_,all,law,swap,_,hit⟩ := moving_swap w xx pd
  obtain ⟨j,back,_⟩ := moving_reverse w all law swap hit
  obtain ⟨S,k,full,keep,next⟩ := moving_lift w yy pc
  obtain ⟨i,jk,_⟩ := am_total w (chart_factor_axis w back) k
  obtain ⟨tot,move⟩ := lift_chain w law all keep full
  exact ⟨Chain R S,i,tot,move,lift_cocycle w keep full back next jk⟩

#print axioms moving_scale
#print axioms moving_swap
#print axioms moving_lift
#print axioms moving_reverse
#print axioms moving_between
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
