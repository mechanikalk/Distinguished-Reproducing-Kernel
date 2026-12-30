import RHMirrorPoint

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

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

/-- One projective condition for both ratios, on either signed plane.
    The first coordinate is the common reference, with no phase choice. -/
theorem mirror_column (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (sign : Bool) (na : ¬ SameRow Q a o)
    (star : hp_conjugate Q e o (a,b,c) (i,j,k))
    (ax : hp_coords Q e o f (a,b,c) x) (iy : hp_coords Q e o f (i,j,k) y) :
    SamePolar Q e o sign a x i y ↔ SymmetricRead Q K L b a ∧ SymmetricRead Q K L c a := by
  have ra : Aligned Q e a := ax.1.1
  have ri : Aligned Q e i := iy.1.1
  refine (polar_row_iff w ra ri).trans ?_
  constructor
  · rintro ⟨l,_,h⟩
    obtain ⟨la,lb,lc⟩ := (coordinate_scalar w ax iy).mp h
    exact ⟨(mirror_factor w k' l' na star.1 star.2.1 la).mpr lb,
      (mirror_factor w k' l' na star.1 star.2.2 la).mpr lc⟩
  rintro ⟨sb,sc⟩
  obtain ⟨l,la⟩ := ap_divide w ra ri na
  have nl : ¬ SameRow Q l o := fun h => na ((aq_star_zero w star.1).mp ((am_zero w la).mpr (.inl h)))
  exact ⟨l,nl,(coordinate_scalar w ax iy).mpr ⟨la,
    (mirror_factor w k' l' na star.1 star.2.1 la).mp sb,
    (mirror_factor w k' l' na star.1 star.2.2 la).mp sc⟩⟩

theorem mirror_ray (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (na : ¬ SameRow Q a o) (star : hp_conjugate Q e o (a,b,c) (i,j,k))
    (ax : hp_coords Q e o f (a,b,c) x) (iy : hp_coords Q e o f (i,j,k) y)
    (read : hs_read Q e o true a x i y q t) :
    (GramCross Q e o true (a,x) (i,y) (i,y) (a,x) e ↔ q = o) ∧
    (q = o ↔ SymmetricRead Q K L b a ∧ SymmetricRead Q K L c a) ∧
    ∀ sign, SamePolar Q e o sign a x i y ↔ q = o := by
  have col := (exact_column_iff w pin read).trans (mirror_column w k' l' true na star ax iy)
  exact ⟨gram_unit (A₁:=(a,x)) (A₂:=(i,y)) w pin read,col,
    fun sign => (mirror_column w k' l' sign na star ax iy).trans col.symm⟩

/-- Even the value of the measurement is independent of a nonzero
    common rescaling. The mirrored point acquires the adjoint factor. -/
theorem mirror_rescale (w : rw_marked Q e o f M D P)
    (nl : ¬ SameRow Q l o) (la : hp_smul Q e o l A B)
    (ac : hp_conjugate Q e o A C) (bd : hp_conjugate Q e o B E)
    (ax : hp_coords Q e o f A x) (bu : hp_coords Q e o f B u)
    (cy : hp_coords Q e o f C y) (ev : hp_coords Q e o f E v) :
    hs_read Q e o sign A.1 x C.1 y q t ↔ hs_read Q e o sign B.1 u E.1 v q t := by
  obtain ⟨m,rm,lm,_⟩ := am_star_total w (ad_axis w la.1)
  have step {a b c d : X} (ab : am_mul Q e o l a b)
      (aa : am_star Q e o a c) (bb : am_star Q e o b d) : am_mul Q e o m c d := by
    obtain ⟨_,mc,_⟩ := am_total w rm c
    exact am_move w mc am_refl am_refl (am_star_congr w (ac_star_product w lm aa ab mc) bb am_refl)
  have ce : hp_smul Q e o m C E :=
    ⟨step la.1 ac.1 bd.1,step la.2.1 ac.2.1 bd.2.1,step la.2.2 ac.2.2 bd.2.2⟩
  have ab := (coordinate_scalar w ax bu).mpr la
  have cd := (coordinate_scalar w cy ev).mpr ce
  exact hs_projective w nl (fun h => nl ((aq_star_zero w lm).mp h)) ab.1 ab.2 cd.1 cd.2

#print axioms mirror_column
#print axioms mirror_ray
#print axioms mirror_rescale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
