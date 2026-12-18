import RHVolumeAction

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
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {R : (X × X) → (X × X) → Prop}


-- Adapted from SignedUnitary.lean 20–81.
/-- The action of the three columns on homogeneous representatives. -/
def hp_action (Q : X → X → Prop) (e o f : X) (F G H : X × X × X) (L M : X × X) :=
  ∃ i j k l, hp_coords Q e o f (L.1,i,j) L.2 ∧ hp_coords Q e o f (M.1,k,l) M.2 ∧
    hp_mulVec Q e o F G H (L.1,i,j) (M.1,k,l)

theorem hp_act (ax : hp_coords Q e o f A x) (uu : hp_coords Q e o f U u)
    (au : hp_mulVec Q e o F G H A U) : hp_action Q e o f F G H (A.1,x) (U.1,u) :=
  ⟨A.2.1,A.2.2,U.2.1,U.2.2,ax,uu,au⟩

theorem hp_action_total (w : rw_marked Q e o f M D P)
    (hf : hp_axes Q e F) (hg : hp_axes Q e G) (hh : hp_axes Q e H) :
    hs_defined Q e (hp_action Q e o f F G H) := by
  intro L rl
  obtain ⟨_,_,ax⟩ := hp_resolve w rl L.2
  obtain ⟨U,au⟩ := hp_vec_total w ax.1 F G H
  obtain ⟨u,uu⟩ := hp_coords_total w (hp_vec_axes w hf hg hh au)
  exact ⟨(U.1,u),hp_act ax uu au⟩

/-- Compare the two candidates for the transported pole on each point
    of the image. The determinant occurs without adjoint in the reading. -/
theorem hp_transport_read (w : rw_marked Q e o f M D P)
    (det : hp_det Q e o F G H d)
    (law : hs_preserves Q e o sign (hp_action Q e o f F G H))
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign U u V v W q)
    (au : hp_mulVec Q e o F G H A U) (bv : hp_mulVec Q e o F G H B V)
    (tz : hp_mulVec Q e o F G H T Z) (zs : hp_coords Q e o f Z s)
    (dm : am_star Q e o d m) (mi : am_mul Q e o m Z.1 a) (ms : am_mul Q e o m s b)
    {L N : X × X} (ln : hp_action Q e o f F G H L N) :
    ∃ r, hs_form Q e o sign N (W.1,q) r ∧ hs_form Q e o sign N (a,b) r := by
  obtain ⟨ax,by',tp,C,ab,ct⟩ := left
  obtain ⟨_,_,wq,E,uv,ew⟩ := right
  obtain ⟨_,_,_,_,yl,jn,yj⟩ := ln
  obtain ⟨i,yc⟩ := hp_dot_total w yl.1 C
  obtain ⟨r,di,_⟩ := am_total w (hp_det_axis w det) i
  have je := hp_volume_dot w det by'.1 yl.1 au bv yj ab uv yc di
  have nz := (law (hp_act yl jn yj) (hp_act tp zs tz) i).mp (hp_evaluate w yl tp ct yc)
  exact ⟨r,hp_evaluate w jn wq ew je,hs_second w nz (am_star_rev w dm) mi ms di⟩

/-- Signed isometries carry poles by the adjoint determinant times the
    image of the old pole. Every test row is reached by the frame theorem. -/
theorem hp_unitary_covariance (w : rw_marked Q e o f M D P)
    (det : hp_det Q e o F G H d)
    (law : hs_preserves Q e o sign (hp_action Q e o f F G H))
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign U u V v W q)
    (au : hp_mulVec Q e o F G H A U) (bv : hp_mulVec Q e o F G H B V)
    (tz : hp_mulVec Q e o F G H T Z) (zs : hp_coords Q e o f Z s)
    (dm : am_star Q e o d m) : hp_smul Q e o m Z W ∧ am_mul Q e o m s q := by
  have all := hp_action_total w det.1 det.2.1 det.2.2.1
  have cover := (hs_preserving_rigid w law all).1
  have rm := am_star_axis w (am_star_rev w dm)
  obtain ⟨I,mi⟩ := hp_smul_total w rm Z
  obtain ⟨b,ms,_⟩ := am_total w rm s
  have ib := hp_coords_scale w zs mi ms
  have eq := hp_separate w (sign := sign) ib right.2.2.1 (by
    intro Y z i j yz yi yw
    obtain ⟨L,_,N,ln,na,nx⟩ := cover (Y.1,z) yz.1.1
    obtain ⟨_,nw,ni⟩ := hp_transport_read w det law left right au bv tz zs dm mi.1 ms ln
    exact am_trans (hs_unique w yi (hs_move w ni na nx am_refl am_refl))
      (hs_unique w (hs_move w nw na nx am_refl am_refl) yw))
  exact ⟨⟨am_move w mi.1 am_refl am_refl eq.1.1,
    am_move w mi.2.1 am_refl am_refl eq.1.2.1,am_move w mi.2.2 am_refl am_refl eq.1.2.2⟩,
    am_move w ms am_refl am_refl eq.2⟩

-- Adapted from SignedRepresentation.lean 19–122.
/-- Each coordinate comparison with the unknown action is forced by its
    three basis images. No additive or multiplicative rule for R is used. -/
theorem hp_basis_test (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R)
    (fx : hp_coords Q e o f F x) (gy : hp_coords Q e o f G y) (hz : hp_coords Q e o f H z)
    (ef : R (e,o) (F.1,x)) (eg : R (o,e) (G.1,y)) (eh : R (o,f) (H.1,z))
    {S T L N : X × X} (st : hp_action Q e o f F G H S T) (ln : R L N)
    (sl : hs_form Q e o sign S L r) : hs_form Q e o sign T N r := by
  obtain ⟨_,_,_,_,ax,tu,au⟩ := st
  obtain ⟨_,_,bl⟩ := hp_resolve w (hs_args w sl).2 L.2
  obtain ⟨i,ll⟩ := hs_total w sign bl.1.1 bl.1.1 L.2 L.2
  obtain ⟨_,_,vn⟩ := hp_resolve w (hs_args w ((law ln ln i).mp ll)).1 N.2
  obtain ⟨C,bc,_⟩ := hp_correct_total w sign bl.1
  obtain ⟨W,vw,hw⟩ := hp_correct_total w sign vn.1
  have cb := hp_correct_rev w bc
  have wv := hp_correct_rev w vw
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have a₀ : hp_coords Q e o f (e,o,o) o :=
    ⟨⟨am_unit,am_null w,am_null w⟩,o,am_zero_left,(zero o).1⟩
  have a₁ : hp_coords Q e o f (o,e,o) e :=
    ⟨⟨am_null w,am_unit,am_null w⟩,o,am_zero_left,(zero e).2⟩
  have a₂ : hp_coords Q e o f (o,o,e) f :=
    ⟨⟨am_null w,am_null w,am_unit⟩,f,am_one_left,(zero f).1⟩
  have d₀ : hp_dot Q e o (e,o,o) C C.1 :=
    ⟨C.1,o,o,o,am_one_left,am_zero_left,am_zero_left,(zero o).1,(zero C.1).2⟩
  have d₁ : hp_dot Q e o (o,e,o) C C.2.1 :=
    ⟨o,C.2.1,o,C.2.1,am_zero_left,am_one_left,am_zero_left,(zero C.2.1).2,(zero C.2.1).1⟩
  have d₂ : hp_dot Q e o (o,o,e) C C.2.2 :=
    ⟨o,o,C.2.2,C.2.2,am_zero_left,am_zero_left,am_one_left,(zero C.2.2).1,(zero C.2.2).1⟩
  have fw := hp_read_dot w fx vn wv ((law ef ln C.1).mp (hp_evaluate w a₀ bl cb d₀))
  have gw := hp_read_dot w gy vn wv ((law eg ln C.2.1).mp (hp_evaluate w a₁ bl cb d₁))
  have hw' := hp_read_dot w hz vn wv ((law eh ln C.2.2).mp (hp_evaluate w a₂ bl cb d₂))
  exact hp_evaluate w tu vn wv (hp_contract w hw au fw gw hw' (hp_read_dot w ax bl cb sl))

theorem hp_matrix_agree (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (fx : hp_coords Q e o f F x) (gy : hp_coords Q e o f G y) (hz : hp_coords Q e o f H z)
    (ef : R (e,o) (F.1,x)) (eg : R (o,e) (G.1,y)) (eh : R (o,f) (H.1,z))
    {S T U : X × X} (st : hp_action Q e o f F G H S T) (su : R S U) :
    SameRow Q T.1 U.1 ∧ SameRow Q T.2 U.2 := by
  have cover := (hs_preserving_rigid w law all).1
  have test {L N : X × X} {r : X} (ln : R L N) (sl : hs_form Q e o sign S L r) :
      hs_form Q e o sign T N r := hp_basis_test w law fx gy hz ef eg eh st ln sl
  obtain ⟨_,_,_,_,ax,tu,_⟩ := st
  obtain ⟨i,ss⟩ := hs_total w sign ax.1.1 ax.1.1 S.2 S.2
  have ru := (hs_args w ((law su su i).mp ss)).1
  apply hs_compare w sign (U := T) (V := U) tu.1.1 ru
  intro B rb
  obtain ⟨L,rl,N,ln,na,nx⟩ := cover B rb
  obtain ⟨r,sl⟩ := hs_total w sign ax.1.1 rl S.2 L.2
  obtain ⟨j,_,rj,_⟩ := am_star_total w (hs_axis w sl)
  exact ⟨j,hs_move w (hs_swap w (test ln sl) rj) na nx am_refl am_refl,
    hs_move w (hs_swap w ((law su ln r).mp sl) rj) na nx am_refl am_refl⟩

theorem hp_action_move (w : rw_marked Q e o f M D P)
    {S T U : X × X} (st : hp_action Q e o f F G H S T)
    (ta : SameRow Q T.1 U.1) (tx : SameRow Q T.2 U.2) : hp_action Q e o f F G H S U := by
  obtain ⟨i,j,k,l,ax,⟨ht,c,lf,sum⟩,a,b,d'⟩ := st
  exact ⟨i,j,k,l,ax,⟨⟨am_along ht.1 ta,ht.2⟩,c,lf,(ag_rows w am_refl am_refl tx).mp sum⟩,
    hp_dot_move w a ta,b,d'⟩

/-- The relation of all matrix outputs is the original action with
    equivalent names allowed for its outputs, restricted to legal inputs. -/
theorem hp_matrix_graph (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (fx : hp_coords Q e o f F x) (gy : hp_coords Q e o f G y) (hz : hp_coords Q e o f H z)
    (ef : R (e,o) (F.1,x)) (eg : R (o,e) (G.1,y)) (eh : R (o,f) (H.1,z))
    (S T : X × X) :
    hp_action Q e o f F G H S T ↔ Aligned Q e S.1 ∧ hs_close Q R S T := by
  constructor
  · intro st
    have rs : Aligned Q e S.1 := by
      obtain ⟨_,_,_,_,ax,_⟩ := st
      exact ax.1.1
    obtain ⟨U,su⟩ := all S rs
    have eq := hp_matrix_agree w law all fx gy hz ef eg eh st su
    exact ⟨rs,U,su,am_rev eq.1,am_rev eq.2⟩
  rintro ⟨rs,U,su,ua,ux⟩
  obtain ⟨V,sv⟩ := hp_action_total w fx.1 gy.1 hz.1 S rs
  have eq := hp_matrix_agree w law all fx gy hz ef eg eh sv su
  exact hp_action_move w sv (am_trans eq.1 ua) (am_trans eq.2 ux)

/-- A total preserving action supplies its own matrix for either sign. -/
theorem hp_matrix_of (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R) :
    ∃ F G H d, hp_det Q e o F G H d ∧ hs_preserves Q e o sign (hp_action Q e o f F G H) ∧
      ∀ S T : X × X, hp_action Q e o f F G H S T ↔ Aligned Q e S.1 ∧ hs_close Q R S T := by
  have axis {S T : X × X} (st : R S T) (rs : Aligned Q e S.1) : Aligned Q e T.1 := by
    obtain ⟨i,ss⟩ := hs_total w sign rs rs S.2 S.2
    exact (hs_args w ((law st st i).mp ss)).1
  obtain ⟨U,ef⟩ := all (e,o) am_unit
  obtain ⟨V,eg⟩ := all (o,e) (am_null w)
  obtain ⟨W,eh⟩ := all (o,f) (am_null w)
  obtain ⟨i,j,fx⟩ := hp_resolve w (axis ef am_unit) U.2
  obtain ⟨k,l,gy⟩ := hp_resolve w (axis eg (am_null w)) V.2
  obtain ⟨m,n,hz⟩ := hp_resolve w (axis eh (am_null w)) W.2
  obtain ⟨d,det⟩ := hp_det_total w fx.1 gy.1 hz.1
  have graph := hp_matrix_graph w law all fx gy hz ef eg eh
  refine ⟨(U.1,i,j),(V.1,k,l),(W.1,m,n),d,det,?_,graph⟩
  intro A B Y Z ay bz r
  obtain ⟨_,_,au,ua,ux⟩ := (graph A Y).mp ay
  obtain ⟨_,_,bv,vb,vy⟩ := (graph B Z).mp bz
  exact (law au bv r).trans ⟨fun h => hs_move w h ua ux vb vy,
    fun h => hs_move w h (am_rev ua) (am_rev ux) (am_rev vb) (am_rev vy)⟩

-- Adapted from SignedUnitNorm.lean 19–74.
/-- Explicit images can be chosen for a given coordinate representative. -/
theorem hp_vec_coords (w : rw_marked Q e o f M D P)
    (det : hp_det Q e o F G H d) (ax : hp_coords Q e o f A x) :
    ∃ U u, hp_mulVec Q e o F G H A U ∧ hp_coords Q e o f U u ∧
      hp_action Q e o f F G H (A.1,x) (U.1,u) := by
  obtain ⟨U,au⟩ := hp_vec_total w ax.1 F G H
  obtain ⟨u,uu⟩ := hp_coords_total w (hp_vec_axes w det.1 det.2.1 det.2.2.1 au)
  exact ⟨U,u,au,uu,hp_act ax uu au⟩

/-- The standard pair has live Gram determinant for either sign.
    Comparing its pole before and after the map determines the modulus
    of the determinant without any positivity assumption on the map. -/
theorem hp_unitary_det (w : rw_marked Q e o f M D P)
    (det : hp_det Q e o F G H d)
    (law : hs_preserves Q e o sign (hp_action Q e o f F G H))
    (dm : am_star Q e o d m) : am_mul Q e o d m e := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have zz : hs_sign Q o sign o o := by
    cases sign with
    | true => exact am_refl
    | false => exact (zero o).1
  obtain ⟨r,er⟩ := hs_sign_total w sign e
  have rr := hs_sign_axis w am_unit er
  have nr : ¬ SameRow Q r o := fun h => am_one_live w ((hs_sign_zero w er).mp h)
  have ax : hp_coords Q e o f (e,o,o) o :=
    ⟨⟨am_unit,am_null w,am_null w⟩,o,am_zero_left,(zero o).1⟩
  have by' : hp_coords Q e o f (o,e,o) e :=
    ⟨⟨am_null w,am_unit,am_null w⟩,o,am_zero_left,(zero e).2⟩
  obtain ⟨aa,ab,_⟩ := hs_basis_read w sign ax zz zz
  obtain ⟨ba,bb,_⟩ := hs_basis_read w sign by' er zz
  have gram : hp_minor Q e o e o o r r := ⟨r,o,am_one_left,am_zero_left,(zero r).1⟩
  obtain ⟨T,p,left⟩ := hp_polar_total w sign ax by'
  obtain ⟨U,u,au,uu,fu⟩ := hp_vec_coords w det ax
  obtain ⟨V,v,bv,vv,gv⟩ := hp_vec_coords w det by'
  obtain ⟨W,q,right⟩ := hp_polar_total w sign uu vv
  obtain ⟨Z,s,tz,zs,hz⟩ := hp_vec_coords w det left.2.2.1
  have tt := (hp_lagrange_minor w left left aa ab ba bb).mp gram
  have ww := (hp_lagrange_minor w right right ((law fu fu e).mp aa) ((law fu gv o).mp ab)
    ((law gv fu o).mp ba) ((law gv gv r).mp bb)).mp gram
  obtain ⟨mz,ms⟩ := hp_unitary_covariance w det law left right au bv tz zs dm
  have md := am_star_rev w dm
  obtain ⟨n,mul,_⟩ := am_total w (am_star_axis w md) d
  obtain ⟨_,mult,_⟩ := am_total w (am_closed w mul (am_star_axis w dm)) r
  have eq := hs_unique w (hs_norm w ((law hz hz r).mp tt) md mz.1 ms mul mult) ww
  have unit := (am_cancel w nr (aq_comm w mult rr) (am_one_right w rr)).mpr eq
  exact am_reverse w (am_move w mul am_refl am_refl unit)

/-- The recovered action has a matrix with unit determinant norm. -/
theorem hp_unitary_of (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R) :
    ∃ F G H d m, hp_det Q e o F G H d ∧ am_star Q e o d m ∧ am_mul Q e o d m e ∧
      hs_preserves Q e o sign (hp_action Q e o f F G H) ∧
      ∀ S T : X × X, hp_action Q e o f F G H S T ↔ Aligned Q e S.1 ∧ hs_close Q R S T := by
  obtain ⟨F,G,H,d,det,keep,graph⟩ := hp_matrix_of w law all
  obtain ⟨m,_,dm,_⟩ := am_star_total w (hp_det_axis w det)
  exact ⟨F,G,H,d,m,det,dm,hp_unitary_det w det keep dm,keep,graph⟩

#print axioms hp_act
#print axioms hp_action_total
#print axioms hp_transport_read
#print axioms hp_unitary_covariance
#print axioms hp_basis_test
#print axioms hp_matrix_agree
#print axioms hp_action_move
#print axioms hp_matrix_graph
#print axioms hp_matrix_of
#print axioms hp_vec_coords
#print axioms hp_unitary_det
#print axioms hp_unitary_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
