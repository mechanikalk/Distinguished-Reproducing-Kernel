import SignedRepresentation

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}
variable {R : (X × X) → (X × X) → Prop}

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

/-- A reversal is the recovered coordinate mirror followed by a
    preserving matrix. The conclusion applies to every mirror name. -/
theorem hp_antiunitary_of (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R) (all : hs_defined Q e R) :
    ∃ F G H d m, hp_det Q e o F G H d ∧ am_star Q e o d m ∧ am_mul Q e o d m e ∧
      hs_preserves Q e o sign (hp_action Q e o f F G H) ∧
      ∀ A B U : X × X, hs_mirror Q e o f A B →
        (hp_action Q e o f F G H B U ↔ hs_close Q R A U) := by
  let S := fun B U : X × X => ∃ A, hs_mirror Q e o f B A ∧ R A U
  have mir : hs_reversal Q e o sign (hs_mirror Q e o f) := hs_mirror_law w sign
  have keep : hs_preserves Q e o sign S := by
    rintro B C U V ⟨_,ba,au⟩ ⟨_,ct,tv⟩ r
    exact (mir ba ct r).trans (law tv au r)
  have full : hs_defined Q e S := by
    intro B rb
    obtain ⟨A,ba⟩ := hs_mirror_total w (A := B) rb
    obtain ⟨U,au⟩ := all A (hs_image_axis w mir ba rb)
    exact ⟨U,A,ba,au⟩
  obtain ⟨F,G,H,d,m,det,dm,unit,linear,graph⟩ := hp_unitary_of w keep full
  refine ⟨F,G,H,d,m,det,dm,unit,linear,?_⟩
  intro A B U ab
  have ba := hs_mirror_back w ab
  have ra : Aligned Q e A.1 := by
    obtain ⟨_,_,_,_,ax,_⟩ := ab
    exact ax.1.1
  have rb := hs_image_axis w mir ab ra
  refine (graph B U).trans ?_
  constructor
  · rintro ⟨_,V,⟨C,bc,cv⟩,va,vx⟩
    obtain ⟨W,aw⟩ := all A ra
    have eq := (hs_row_iff w law all ra (hs_image_axis w mir bc rb) aw cv).mp
      (hs_mirror_unique w ba bc)
    exact ⟨W,aw,am_trans eq.1 va,am_trans eq.2 vx⟩
  rintro ⟨V,av,va,vx⟩
  exact ⟨rb,V,⟨A,ba,av⟩,va,vx⟩

#print axioms hp_vec_coords
#print axioms hp_unitary_det
#print axioms hp_unitary_of
#print axioms hp_antiunitary_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
