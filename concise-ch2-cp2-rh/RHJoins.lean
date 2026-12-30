import RHVolumeMatrix
import RHPolarRows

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

/-- The join is read off by testing vanishing of oriented volumes.
    No pole, choice of scale, or signed metric occurs in this test. -/
def SameJoin (Q : X → X → Prop) (e o : X) (A B U V : X × X × X) :=
  ∀ C, hp_det Q e o A B C o ↔ hp_det Q e o U V C o

theorem pole_eval_iff (w : rw_marked Q e o f M D P)
    (pol : hp_polar Q e o f sign A x B y T p) (cz : hp_coords Q e o f C z) :
    hp_det Q e o A B C r ↔ hs_pair Q e o sign C.1 z T.1 p r := by
  obtain ⟨ax,by',tp,W,ab,wt⟩ := pol
  refine ⟨?_,fun h => ⟨ax.1,by'.1,cz.1,W,ab,hp_read_dot w cz tp wt h⟩⟩
  intro vol
  obtain ⟨_,dot⟩ := hp_dot_total w cz.1 W
  have eq := hp_det_unique w ⟨ax.1,by'.1,cz.1,W,ab,dot⟩ vol
  exact hp_evaluate w cz tp wt (hp_dot_move w dot eq)

/-- This equivalence also covers dependent pairs and null poles. -/
theorem join_polar_iff (w : rw_marked Q e o f M D P)
    (ab : hp_polar Q e o f sign A x B y T p) (uv : hp_polar Q e o f sign U u V v Z s) :
    SameJoin Q e o A B U V ↔ SamePolar Q e o sign T.1 p Z.1 s := by
  constructor
  · intro joins c z
    have both (rc : Aligned Q e c) :
        hs_pair Q e o sign c z T.1 p o ↔ hs_pair Q e o sign c z Z.1 s o := by
      obtain ⟨_,_,cz⟩ := hp_resolve w rc z
      exact (pole_eval_iff w ab cz).symm.trans ((joins _).trans (pole_eval_iff w uv cz))
    exact ⟨fun h => (both (hs_args w h).1).mp h,fun h => (both (hs_args w h).1).mpr h⟩
  intro same C
  have both (hc : hp_axes Q e C) :
      hp_det Q e o A B C o ↔ hp_det Q e o U V C o := by
    obtain ⟨z,cz⟩ := hp_coords_total w hc
    exact (pole_eval_iff w ab cz).trans ((same C.1 z).trans (pole_eval_iff w uv cz).symm)
  exact ⟨fun h => (both h.2.2.1).mp h,fun h => (both h.2.2.1).mpr h⟩

theorem join_ray_iff (w : rw_marked Q e o f M D P)
    (ab : hp_polar Q e o f sign A x B y T p) (uv : hp_polar Q e o f sign U u V v Z s) :
    SameJoin Q e o A B U V ↔ ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (T.1,p) (Z.1,s) :=
  (join_polar_iff w ab uv).trans (polar_row_iff w ab.2.2.1.1.1 uv.2.2.1.1.1)

/-- Any two linear combinations preserve vanishing. There is no
    invertibility condition on the change of columns. -/
theorem join_combination (w : rw_marked Q e o f M D P)
    (hu : hp_axes Q e U) (hv : hp_axes Q e V)
    (one : ∃ a c, hp_span Q e o a c A B U) (two : ∃ b d, hp_span Q e o b d A B V)
    (vol : hp_det Q e o A B C o) : hp_det Q e o U V C o := by
  obtain ⟨a,c,ac⟩ := one
  obtain ⟨b,d,bd⟩ := two
  obtain ⟨_,_,ai,_,_⟩ := ac.1
  obtain ⟨_,_,bi,_,_⟩ := bd.1
  obtain ⟨r,det⟩ := hp_minor_total w (ad_axis w ai) (ad_axis w bi) c d
  have ch : hp_change Q e o A B U V r := ⟨a,b,c,d,det,ac,bd⟩
  obtain ⟨ha,hb,hc,W,ab,cw⟩ := vol
  have rr := hp_change_axis w ch
  obtain ⟨Z,rz⟩ := hp_smul_total w rr W
  have rw' := hp_dot_scale w (hp_dot_swap w (hp_wedge_axes w hb ab) cw) rz
    (am_zero_right w rr)
  exact ⟨hu,hv,hc,Z,hp_change_wedge w ha hb ab ch rz,hp_dot_swap w hc rw'⟩

/-- Equality of the two generated spans suffices. The coefficients
    for the two directions need not be compatible choices. -/
theorem join_of_span (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B) (hu : hp_axes Q e U) (hv : hp_axes Q e V)
    (same : ∀ C, (∃ a c, hp_span Q e o a c A B C) ↔ (∃ b d, hp_span Q e o b d U V C)) :
    SameJoin Q e o A B U V := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have first (L R : X × X × X) : hp_span Q e o e o L R L :=
    ⟨⟨_,_,am_one_left,am_zero_left,(zero _).2⟩,
     ⟨_,_,am_one_left,am_zero_left,(zero _).2⟩,⟨_,_,am_one_left,am_zero_left,(zero _).2⟩⟩
  have last (L R : X × X × X) : hp_span Q e o o e L R R :=
    ⟨⟨_,_,am_zero_left,am_one_left,(zero _).1⟩,
     ⟨_,_,am_zero_left,am_one_left,(zero _).1⟩,⟨_,_,am_zero_left,am_one_left,(zero _).1⟩⟩
  exact fun _ => ⟨join_combination w hu hv ((same U).mpr ⟨_,_,first U V⟩)
    ((same V).mpr ⟨_,_,last U V⟩),join_combination w ha hb ((same A).mp ⟨_,_,first A B⟩)
    ((same B).mp ⟨_,_,last A B⟩)⟩

/-- The signed spread graph depends only on the two joins. The new
    representatives may even lie on the null cone. -/
theorem join_line_iff (w : rw_marked Q e o f M D P) (sign : Bool)
    {x' y' u' v' : X}
    (ax : hp_coords Q e o f A x) (by' : hp_coords Q e o f B y)
    (fu : hp_coords Q e o f F u) (gv : hp_coords Q e o f G v)
    (ux : hp_coords Q e o f U x') (vy : hp_coords Q e o f V y')
    (wu : hp_coords Q e o f W u') (zv : hp_coords Q e o f Z v')
    (left : SameJoin Q e o A B U V) (right : SameJoin Q e o F G W Z) :
    hp_line Q e o sign A.1 x B.1 y F.1 u G.1 v q t ↔
      hp_line Q e o sign U.1 x' V.1 y' W.1 u' Z.1 v' q t := by
  obtain ⟨_,_,ab⟩ := hp_polar_total w sign ax by'
  obtain ⟨_,_,fg⟩ := hp_polar_total w sign fu gv
  obtain ⟨_,_,uv⟩ := hp_polar_total w sign ux vy
  obtain ⟨_,_,wz⟩ := hp_polar_total w sign wu zv
  obtain ⟨_,nl,la,lx⟩ := (join_ray_iff w ab uv).mp left
  obtain ⟨_,nm,mb,my⟩ := (join_ray_iff w fg wz).mp right
  exact (hp_line_iff w ab fg).trans ((hs_projective w nl nm la lx mb my).trans
    (hp_line_iff w uv wz).symm)

#print axioms pole_eval_iff
#print axioms join_polar_iff
#print axioms join_ray_iff
#print axioms join_combination
#print axioms join_of_span
#print axioms join_line_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
