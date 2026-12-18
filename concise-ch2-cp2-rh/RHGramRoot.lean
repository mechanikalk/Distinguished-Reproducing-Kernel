import RHGramTriangle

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
variable {A B C U V W : X × X}

/-- Every positive representative is its own diagonal root times a unit
    representative. Only the original point's diagonal is used. -/
theorem gram_unit_representative (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pa : ∃ d, hs_form Q e o sign A A d ∧ ro_positive Q e o d) :
    ∃ p U, DiagonalRoot Q e o (hs_form Q e o sign) A p ∧
      hs_smul Q e o p U A ∧ hs_form Q e o sign U U e := by
  obtain ⟨p,hp⟩ := diagonal_root (U:=hs_form Q e o sign) (α:=A) w pin pa
  obtain ⟨d,aa,pp,sq⟩ := hp
  have rp := ad_axis w sq
  obtain ⟨x,xp⟩ := ap_divide w rp (hs_args w aa).1 pp.2
  obtain ⟨y,py⟩ := divide_vector w rp pp.2 A.2
  have scale : hs_smul Q e o p (x,y) A := ⟨aq_comm w xp rp,py⟩
  obtain ⟨_,uu⟩ := hs_total w sign (ad_axis w xp) (ad_axis w xp) y y
  obtain ⟨_,dr,other⟩ := gram_factor (A₁:=(x,y)) (A₃:=(x,y)) w uu scale scale (ro_self w pp.1) sq
  have eq := (am_cancel w (aq_live w sq pp.2 pp.2) dr (am_one_right w (hs_axis w aa))).mpr
    (hs_unique w other aa)
  exact ⟨p,(x,y),⟨d,aa,pp,sq⟩,scale,
    hs_swap w uu (am_star_move w (hs_adjoint w uu uu) am_refl eq)⟩

/-- In the unit representatives the outgoing Gram entry is exactly the
    original amplitude, with both square roots fixed by positivity. -/
theorem gram_unit_amplitude (w : rw_marked Q e o f M D P)
    (hp : DiagonalRoot Q e o (hs_form Q e o sign) A p)
    (hq : DiagonalRoot Q e o (hs_form Q e o sign) B q)
    (one : hs_smul Q e o p U A) (two : hs_smul Q e o q V B)
    (uu : hs_form Q e o sign U U e) (vv : hs_form Q e o sign V V e) :
    OutgoingRatio Q e o (hs_form Q e o sign) U V x ↔
      Amplitude Q e o (hs_form Q e o sign) A B x := by
  obtain ⟨r,uv⟩ := hs_total w sign (hs_args w uu).1 (hs_args w vv).1 U.2 V.2
  obtain ⟨rp,np⟩ := diagonal_live w hp
  obtain ⟨rq,nq⟩ := diagonal_live w hq
  obtain ⟨t,pq,_⟩ := am_total w rp q
  have fixed : am_star Q e o q q := by
    obtain ⟨_,_,pos,_⟩ := hq
    exact ro_self w pos.1
  obtain ⟨a,tr,ab⟩ := gram_factor w uv one two fixed pq
  have rt := am_closed w pq rq
  refine (gram_ratio_at (A:=U) (B:=V) w uu uv).trans ?_
  constructor
  · rintro ⟨_,xe⟩
    have eq := am_congr w (am_one_right w (ad_axis w xe)) xe am_refl am_refl
    exact ⟨p,q,t,a,hp,hq,pq,ab,am_move w (aq_comm w tr (hs_axis w uv)) (am_rev eq) am_refl am_refl⟩
  intro h
  obtain ⟨_,xt,ab'⟩ := amplitude_product (U:=hs_form Q e o sign) w
    (fun _ _ _ _ => hs_unique w) h hp hq pq
  have eq := (am_cancel w (aq_live w pq np nq) (aq_comm w xt rt) tr).mpr (hs_unique w ab' ab)
  exact ⟨am_one_live w,am_move w (am_one_right w (ad_axis w xt)) am_refl am_refl eq⟩

/-- Supply one set of representatives to all six off-diagonal entries.
    It can be used for determinants and the full characteristic pencil. -/
theorem gram_unit_matrix (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pa : ∃ d, hs_form Q e o sign A A d ∧ ro_positive Q e o d)
    (pb : ∃ d, hs_form Q e o sign B B d ∧ ro_positive Q e o d)
    (pc : ∃ d, hs_form Q e o sign C C d ∧ ro_positive Q e o d) :
    ∃ i j k U V W, hs_smul Q e o i U A ∧ hs_smul Q e o j V B ∧ hs_smul Q e o k W C ∧
      ¬ SameRow Q i o ∧ ¬ SameRow Q j o ∧ ¬ SameRow Q k o ∧
      hs_form Q e o sign U U e ∧ hs_form Q e o sign V V e ∧ hs_form Q e o sign W W e ∧
      (∀ x, OutgoingRatio Q e o (hs_form Q e o sign) U V x ↔ Amplitude Q e o (hs_form Q e o sign) A B x) ∧
      (∀ x, OutgoingRatio Q e o (hs_form Q e o sign) U W x ↔ Amplitude Q e o (hs_form Q e o sign) A C x) ∧
      (∀ x, OutgoingRatio Q e o (hs_form Q e o sign) V U x ↔ Amplitude Q e o (hs_form Q e o sign) B A x) ∧
      (∀ x, OutgoingRatio Q e o (hs_form Q e o sign) V W x ↔ Amplitude Q e o (hs_form Q e o sign) B C x) ∧
      (∀ x, OutgoingRatio Q e o (hs_form Q e o sign) W U x ↔ Amplitude Q e o (hs_form Q e o sign) C A x) ∧
      (∀ x, OutgoingRatio Q e o (hs_form Q e o sign) W V x ↔ Amplitude Q e o (hs_form Q e o sign) C B x) := by
  obtain ⟨i,U,hi,ia,uu⟩ := gram_unit_representative w pin pa
  obtain ⟨j,V,hj,jb,vv⟩ := gram_unit_representative w pin pb
  obtain ⟨k,W,hk,kc,ww⟩ := gram_unit_representative w pin pc
  exact ⟨i,j,k,U,V,W,ia,jb,kc,(diagonal_live w hi).2,(diagonal_live w hj).2,(diagonal_live w hk).2,
    uu,vv,ww,fun _ => gram_unit_amplitude w hi hj ia jb uu vv,
    fun _ => gram_unit_amplitude w hi hk ia kc uu ww,
    fun _ => gram_unit_amplitude w hj hi jb ia vv uu,
    fun _ => gram_unit_amplitude w hj hk jb kc vv ww,
    fun _ => gram_unit_amplitude w hk hi kc ia ww uu,
    fun _ => gram_unit_amplitude w hk hj kc jb ww vv⟩

#print axioms gram_unit_representative
#print axioms gram_unit_amplitude
#print axioms gram_unit_matrix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
