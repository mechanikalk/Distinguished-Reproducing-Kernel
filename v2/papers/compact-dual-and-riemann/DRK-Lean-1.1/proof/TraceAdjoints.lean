import ThermalThree

/-! What the adjoints detect before the blank. -/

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

/-- Retain the reciprocal identity from thermal_pair_inputs alongside the pairing. -/
theorem trace_skew_inputs (w : rw_marked Q e o f M D P)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ p q a b x y, Aligned Q e p ∧ Aligned Q e q ∧
      ap_value Q e o p p a ∧ ap_value Q e o q q b ∧
      (∃ t, IntrinsicSum Q a a t ∧ IntrinsicSum Q t t e) ∧
      (∃ t, IntrinsicSum Q b b t ∧ IntrinsicSum Q t b e) ∧
      (∀ u v, ap_value Q e o u v p → L u v x) ∧
      (∀ u v, ap_value Q e o u v q → L u v y) ∧
      am_mul Q e o x y e ∧ ∃ n, IntrinsicSum Q e n o ∧ ap_value Q e o x y n := by
  obtain ⟨p,a,t,A,C,m,v,n,rp,pp,aa,tt,ta,pm,Ap,ac,AC,vA,neg,cv⟩ := thermal_pair_shift w
  have rA := ad_axis w AC
  have nA : ¬ SameRow Q A o := fun z => pm.2 ((am_zero w AC).mpr (.inl z))
  obtain ⟨B,rB,_,_,AB,_⟩ := am_inverse w rA nA
  obtain ⟨q,rq,qB,_⟩ := ah_subtract w am_unit rB
  have Bq := an_swap w qB
  obtain ⟨b,qq,_⟩ := ap_total w q q
  have third := thermal_pair_third w pp aa tt ta Ap ac AC AB Bq neg qq
  obtain ⟨y,cy,ry⟩ := denominator_cube w rA
  obtain ⟨x,cx,rx⟩ := denominator_cube w rB
  obtain ⟨z,cz,_⟩ := denominator_cube w (am_star_axis w (am_star_rev w ac))
  obtain ⟨_,yx,_⟩ := am_total w ry x
  have unit : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  have inv := am_move w yx am_refl am_refl (cube_same w (hs_cube_product w cy cx AB yx) unit)
  have BC := aq_comm w (am_compose w vA AB (am_one_right w (ad_axis w vA))) rB
  obtain ⟨_,xz,_⟩ := am_total w rx z
  have prod := am_move w xz am_refl am_refl (cube_same w (hs_cube_product w cx cz BC xz) cv)
  have xy := hs_pair_product w (am_star_rev w (cube_adjoint w ac cy cz)) prod
  refine ⟨p,q,a,b,x,y,rp,rq,pp,qq,⟨t,aa,tt⟩,third,?_,?_,
    am_reverse w inv,n,neg,xy⟩
  · intro u v uv
    obtain ⟨c,pc⟩ := (an_group w).reversible.onto p o
    obtain ⟨d,AA,Ad⟩ := cy
    exact (lp _ _ _).mpr ⟨p,c,y,uv,pc,⟨A,d,ro_back w Ap pc,AA,Ad⟩,.inr inv⟩
  intro u v uv
  obtain ⟨c,qc⟩ := (an_group w).reversible.onto q o
  obtain ⟨d,BB,Bd⟩ := cx
  exact (lp _ _ _).mpr ⟨q,c,x,uv,qc,⟨B,d,ro_back w Bq qc,BB,Bd⟩,.inr (am_reverse w inv)⟩

/-- On reciprocal scalar rows the pairing is −1 precisely when the second row is skew. -/
theorem trace_skew_iff (w : rw_marked Q e o f M D P)
    (neg : IntrinsicSum Q e n o) (xy : am_mul Q e o x y e) :
    ap_value Q e o x y n ↔ ∃ z, am_star Q e o y z ∧ IntrinsicSum Q y z o := by
  have rx := ad_axis w xy
  have yx := am_reverse w xy
  have ry := ad_axis w yx
  constructor
  · intro read
    obtain ⟨z,_,yz,zy,_⟩ := am_star_total w ry
    obtain ⟨_,prod,_⟩ := am_total w rx z
    have xz := am_move w prod am_refl am_refl (ap_unique w (hs_pair_product w zy prod) read)
    obtain ⟨_,yn,_⟩ := am_total w ry n
    have nz := am_move w yn am_refl am_refl (am_rev (am_assoc w yx xz am_one_left yn))
    exact ⟨z,yz,(an_right w neg ry).mp nz⟩
  rintro ⟨z,yz,zero⟩
  obtain ⟨_,prod,_⟩ := am_total w rx z
  have eq := an_unique w (ag_distrib w zero xy prod (am_zero_right w rx)) neg
  exact hs_pair_product w (am_star_rev w yz) (am_move w prod am_refl am_refl eq)

/-- No pairing, blank output or stage index in this test. -/
def TraceSkewPair (Q : X → X → Prop) (e o : X) (U : X → Prop) : Prop :=
  ∃ x y a b, U x ∧ U y ∧ am_mul Q e o x y e ∧
    am_star Q e o x a ∧ IntrinsicSum Q x a o ∧ am_star Q e o y b ∧ IntrinsicSum Q y b o

/-- The two slot calculations in RHAdjoint.adjoint_pairing, using the
    archived pairing laws. All inputs may range outside the scalar line. -/
theorem trace_move_adjoint (w : rw_marked Q e o f M D P)
    (star : am_star Q e o c m) (left : am_mul Q e o c x y)
    (right : am_mul Q e o m u v) :
    ap_value Q e o y u a ↔ ap_value Q e o x v a := by
  obtain ⟨b,xu,_⟩ := ap_total w x u
  obtain ⟨_,cb,_⟩ := am_total w (am_star_axis w star) b
  have l := ap_linear w xu left cb
  have r := aq_second w xu (am_star_rev w star) right cb
  exact ⟨fun h => ap_compat w r am_refl am_refl (ap_unique w l h),
    fun h => ap_compat w l am_refl am_refl (ap_unique w r h)⟩

/-- As in joint_operators, move the skew multiplier to the other slot
    and reverse the sign on the vector in that slot. -/
theorem trace_move_skew (w : rw_marked Q e o f M D P) (star : am_star Q e o c m)
    (neg : IntrinsicSum Q c m o) :
    ∀ r s u v t a, am_mul Q e o c r s → am_mul Q e o c u v → IntrinsicSum Q v t o →
      (ap_value Q e o s u a ↔ ap_value Q e o r t a) := by
  intro r s u v t a rs uv vt
  obtain ⟨_,mul,_⟩ := am_total w (am_star_axis w (am_star_rev w star)) u
  have same := an_unique w (ad_right w (an_group w) neg uv mul am_zero_left) vt
  exact trace_move_adjoint w star rs (am_move w mul am_refl am_refl same)

theorem trace_skew_emits (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    {U : X → Prop} (pair : TraceSkewPair Q e o U) :
    ∃ x y n, U x ∧ U y ∧ IntrinsicSum Q e n o ∧ am_star Q e o n n ∧
      am_mul Q e o x y e ∧
      (∃ b c, am_star Q e o x b ∧ IntrinsicSum Q x b o ∧ am_star Q e o y c ∧ IntrinsicSum Q y c o) ∧
      (∀ r s u v t a, am_mul Q e o x r s → am_mul Q e o x u v → IntrinsicSum Q v t o →
        (ap_value Q e o s u a ↔ ap_value Q e o r t a)) ∧
      (∀ r s u v t a, am_mul Q e o y r s → am_mul Q e o y u v → IntrinsicSum Q v t o →
        (ap_value Q e o s u a ↔ ap_value Q e o r t a)) ∧
      (∀ r s u v a, am_mul Q e o n r s → am_mul Q e o n u v →
        (ap_value Q e o s u a ↔ ap_value Q e o r v a)) ∧
      ap_value Q e o x y n ∧ ap_value Q e o y x n ∧ K x y o ∧ K y x o := by
  obtain ⟨x,y,a,b,ux,uy,inv,xa,plus,yb,sum⟩ := pair
  obtain ⟨n,neg⟩ := (an_group w).reversible.onto e o
  have xy := (trace_skew_iff w neg inv).mpr ⟨b,yb,sum⟩
  have yx := (trace_skew_iff w neg (am_reverse w inv)).mpr ⟨a,xa,plus⟩
  exact ⟨x,y,n,ux,uy,neg,an_self w neg,inv,⟨a,b,xa,plus,yb,sum⟩,
    trace_move_skew w xa plus,trace_move_skew w yb sum,
    fun _ _ _ _ _ rs uv => trace_move_adjoint w (an_self w neg) rs uv,xy,yx,
    (kc _ _ _).mpr ⟨n,xy,o,o,neg,am_zero_left,am_zero_left⟩,
    (kc _ _ _).mpr ⟨n,yx,o,o,neg,am_zero_left,am_zero_left⟩⟩

/-- Between the first and second replacements the two matchings can
    first supply a skew pair of reciprocals together. -/
theorem trace_skew_ready (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let F := PairedOutputs Q e o K L
    let U₁ := F (SameRow Q e)
    let U₂ := F U₁
    TraceSkewPair Q e o U₂ := by
  intro F U₁ U₂
  obtain ⟨d,ed,_⟩ := (compact_entries w kc).2.2 e
  have start : U₁ e := thermal_pair_unit w kc lp (x:=e) am_refl e am_refl
  have diag : U₁ d := .inl ⟨e,e,am_refl,am_refl,ed⟩
  obtain ⟨p,q,a,b,x,y,rp,rq,pp,qq,⟨_,aa,ii⟩,⟨_,bb,jb⟩,first,second,inv,n,neg,xy⟩ :=
    trace_skew_inputs w lp
  obtain ⟨na,nb,u,_,_,_,uu,mu,hm,ap,bp,sphere⟩ :=
    thermal_pair_shells w kc lp start diag ed (ro_diag w pp) aa ii bb jb
  obtain ⟨v,vv,uv⟩ := thermal_pair_interpolate w ee uu pp na rp ap hm
  obtain ⟨t,tt,ut⟩ := thermal_pair_interpolate w ee uu qq nb rq bp hm
  obtain ⟨r,xr,xsum⟩ := (trace_skew_iff w neg (am_reverse w inv)).mp (ap_swap w xy (an_self w neg))
  obtain ⟨s,ys,ysum⟩ := (trace_skew_iff w neg inv).mp xy
  exact ⟨x,y,r,s,.inr ⟨u,v,mu,sphere v vv,first u v uv⟩,
    .inr ⟨u,t,mu,sphere t tt,second u t ut⟩,inv,xr,xsum,ys,ysum⟩

/-- Exact equivalence for generated stages only. There is no assertion
    that every pair producing a blank is a skew reciprocal pair. -/
theorem trace_skew_cut (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let F := PairedOutputs Q e o K L
    let U₀ := SameRow Q e
    let U₁ := F U₀
    let U₂ := F U₁
    ∀ n U, PairedAfter Q e o K L n U →
      (TraceSkewPair Q e o U ↔ F U o) ∧ (F U o ↔ ∀ z, U₂ z → U z) := by
  intro F U₀ U₁ U₂ n U run
  have first : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  have one : PairedAfter Q e o K L e U₁ := fun _ start next =>
    next o e _ (start o am_refl) first
  have early : F U o → ∀ z, U₂ z → U z := fun hit =>
    (thermal_paired_cut w kc lp one n U run).resolve_left
      (fun le => thermal_second_no_blank w kc lp (thermal_pair_map Q e o K L le o hit))
  have ready : (∀ z, U₂ z → U z) → TraceSkewPair Q e o U := by
    intro sub
    obtain ⟨x,y,a,b,ux,uy,rest⟩ := trace_skew_ready w ee kc lp
    exact ⟨x,y,a,b,sub x ux,sub y uy,rest⟩
  have emit : TraceSkewPair Q e o U → F U o := by
    intro pair
    obtain ⟨x,y,_,ux,uy,_,_,_,_,_,_,_,_,_,xy,_⟩ := trace_skew_emits w kc pair
    exact .inl ⟨x,y,ux,uy,xy⟩
  exact ⟨⟨emit,fun h => ready (early h)⟩,⟨early,fun h => emit (ready h)⟩⟩

#print axioms trace_skew_cut
end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
