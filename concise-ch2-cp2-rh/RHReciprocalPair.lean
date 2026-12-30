import RHDefectProjectorReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d x y n t : X}

/-- In the unit chart the leading coordinate fixes the scalar relating
    the two representatives. Both remaining rows must therefore agree. -/
theorem reciprocal_polar (w : rw_marked Q e o f M D P)
    (ax : hp_coords Q e o f (e,a,b) x) (cy : hp_coords Q e o f (e,c,d) y) :
    SamePolar Q e o true e x e y ↔ SameRow Q a c ∧ SameRow Q b d := by
  refine (polar_row_iff w am_unit am_unit).trans ?_
  constructor
  · rintro ⟨_,_,mul⟩
    obtain ⟨le,la,lb⟩ := (coordinate_scalar w ax cy).mp mul
    have el := am_congr w le (am_one_right w (ad_axis w le)) am_refl am_refl
    exact ⟨am_congr w am_one_left la el am_refl,am_congr w am_one_left lb el am_refl⟩
  rintro ⟨ac,bd⟩
  exact ⟨e,am_one_live w,(coordinate_scalar w ax cy).mpr
    ⟨am_one_left,hs_exact_name ac,hs_exact_name bd⟩⟩

/-- The two reciprocal-adjoint coordinates each contribute one, as does
    the leading unit. Hence the comparison is always three and never zero. -/
theorem reciprocal_pair (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e n) (ne : IntrinsicSum Q n e t)
    (ax : hp_coords Q e o f (e,a,b) x) (cy : hp_coords Q e o f (e,c,d) y)
    (ac : ∃ j, am_star Q e o c j ∧ am_mul Q e o a j e)
    (bd : ∃ k, am_star Q e o d k ∧ am_mul Q e o b k e) :
    hs_pair Q e o true e x e y t ∧ ¬ hs_pair Q e o true e x e y o ∧
      (SamePolar Q e o true e x e y ↔ SameRow Q a c ∧ SameRow Q b d) := by
  obtain ⟨j,cj,aj⟩ := ac
  obtain ⟨k,dk,bk⟩ := bd
  have correct : hp_correct Q e o true (e,j,k) (e,c,d) :=
    ⟨c,d,am_star_one,am_star_rev w cj,am_star_rev w dk,am_refl,am_refl⟩
  have hit := hp_evaluate w ax cy correct ⟨e,e,e,n,am_one_left,aj,bk,ee,an_swap w ne⟩
  exact ⟨hit,fun zero => (three_positive w ee ne).2 (hs_unique w hit zero),
    reciprocal_polar w ax cy⟩

#print axioms reciprocal_polar
#print axioms reciprocal_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
