import SignedFrame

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
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- Every legal input participates. No choice of a function on labels. -/
def hs_defined (Q : X → X → Prop) (e : X) (R : (X × X) → (X × X) → Prop) :=
  ∀ A : X × X, Aligned Q e A.1 → ∃ U, R A U

/-- Allow another name for either of the two output rows. -/
def hs_close (Q : X → X → Prop) (R : (X × X) → (X × X) → Prop) (A U : X × X) :=
  ∃ V, R A V ∧ SameRow Q V.1 U.1 ∧ SameRow Q V.2 U.2

theorem hs_include (h : R A U) : hs_close Q R A U := ⟨U,h,am_refl,am_refl⟩

theorem hs_move (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r)
    (ac : SameRow Q a c) (xu : SameRow Q x u) (bd : SameRow Q b d) (yv : SameRow Q y v) :
    hs_pair Q e o sign c u d v r := by
  obtain ⟨i,j,k,t,bi,ai,xy,kt,jt⟩ := h
  exact ⟨i,j,k,t,am_star_move w bi bd am_refl,am_move w ai ac am_refl am_refl,
    ap_compat w xy xu yv am_refl,kt,jt⟩

theorem hs_close_law (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R) :
    hs_reversal Q e o sign (hs_close Q R) := by
  rintro A B U V ⟨_,au,h,i⟩ ⟨_,bv,j,k⟩ r
  exact (law au bv r).trans ⟨fun g => hs_move w g j k h i,
    fun g => hs_move w g (am_rev j) (am_rev k) (am_rev h) (am_rev i)⟩

theorem hs_frame_image (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    (frame : hs_frame Q e o sign A B C) (au : R A U) (bv : R B V) (cw : R C W) :
    hs_frame Q e o sign U V W := by
  obtain ⟨na,nb,nc,ab,ac,bc⟩ := frame
  exact ⟨fun g => na ((law au au o).mpr g),fun g => nb ((law bv bv o).mpr g),
    fun g => nc ((law cw cw o).mpr g),hs_swap w ((law au bv o).mp ab) am_star_zero,
    hs_swap w ((law au cw o).mp ac) am_star_zero,hs_swap w ((law bv cw o).mp bc) am_star_zero⟩

/-- Three images suffice to reconstruct a preimage on rows. Totality is
    used once more at the reconstructed input. -/
theorem hs_cover (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    (all : hs_defined Q e R) : hs_onto Q e (hs_close Q R) := by
  obtain ⟨U,au⟩ := all (e,o) am_unit
  obtain ⟨V,bv⟩ := all (o,e) (am_null w)
  obtain ⟨W,cw⟩ := all (o,f) (am_null w)
  have frame := hs_frame_image w law (hs_basis_frame w sign) au bv cw
  intro T rt
  obtain ⟨i,tu⟩ := hs_total w sign rt (hs_image_axis w law au am_unit) T.2 U.2
  obtain ⟨j,tv⟩ := hs_total w sign rt (hs_image_axis w law bv (am_null w)) T.2 V.2
  obtain ⟨k,tw⟩ := hs_total w sign rt (hs_image_axis w law cw (am_null w)) T.2 W.2
  obtain ⟨A,ra,ai,aj,ak⟩ := hs_basis_solve w sign (hs_axis w tu) (hs_axis w tv) (hs_axis w tw)
  obtain ⟨Z,az⟩ := all A ra
  exact ⟨A,ra,Z,az,hs_frame_compare w frame (U := Z) (V := T)
    ((law au az i).mp ai) tu ((law bv az j).mp aj) tv ((law cw az k).mp ak) tw⟩

/-- Row equality is both preserved and reflected. In particular the
    result is single valued on rows even for a many-valued relation. -/
theorem hs_row_iff (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    (all : hs_defined Q e R) (ra : Aligned Q e A.1) (rb : Aligned Q e B.1)
    (au : R A U) (bv : R B V) :
    SameRow Q A.1 B.1 ∧ SameRow Q A.2 B.2 ↔ SameRow Q U.1 V.1 ∧ SameRow Q U.2 V.2 := by
  constructor
  · rintro ⟨ab,xy⟩
    apply hs_compare w sign (U := U) (V := V) (hs_image_axis w law au ra) (hs_image_axis w law bv rb)
    intro T rt
    obtain ⟨C,rc,ct⟩ := hs_cover w law all T rt
    obtain ⟨r,ac⟩ := hs_total w sign ra rc A.2 C.2
    have closedLaw : hs_reversal Q e o sign (hs_close Q R) := hs_close_law w law
    exact ⟨r,(closedLaw (hs_include au) ct r).mp ac,
      (closedLaw (hs_include bv) ct r).mp (hs_move w ac ab xy am_refl am_refl)⟩
  rintro ⟨uv,pq⟩
  apply hs_compare w sign (U := A) (V := B) ra rb
  intro C rc
  obtain ⟨T,ct⟩ := all C rc
  obtain ⟨r,ca⟩ := hs_total w sign rc ra C.2 A.2
  exact ⟨r,ca,(law ct bv r).mpr (hs_move w ((law ct au r).mp ca) uv pq am_refl am_refl)⟩

#print axioms hs_defined
#print axioms hs_close
#print axioms hs_include
#print axioms hs_move
#print axioms hs_close_law
#print axioms hs_frame_image
#print axioms hs_cover
#print axioms hs_row_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
