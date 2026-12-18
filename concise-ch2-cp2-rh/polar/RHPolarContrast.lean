import RHZonalDensity
import RHRadialDensity
import RHShellRadius
import RHShell
import RHCubeBound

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
variable {K L : X → X → X → Prop} {sign : Bool}


/-- The positive scale is determined by the signed reading at the origin.
    In radial notation, t = η and C² = t = 1/D. -/
theorem polar_contrast_scale (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (read : hs_read Q e o sign e x e o q t) (diag : hs_pair Q e o sign e x e x d)
    (pd : ro_positive Q e o d) :
    ∃ c, ro_positive Q e o c ∧ am_mul Q e o c c t ∧ am_mul Q e o t d e ∧
      ∀ b, ro_positive Q e o b → am_mul Q e o b b t → b = c := by
  have td := radial_inverse w diag read
  obtain ⟨⟨a,st,sq⟩,nt⟩ := inverse_positive w pd (am_reverse w td)
  have na := fun h => nt ((am_zero w sq).mpr (.inl h))
  obtain ⟨c,_,pc,cc,_⟩ := normalize w pin (ad_axis w sq) na ⟨a,st,sq⟩
  refine ⟨c,pc,cc,td,?_⟩
  intro b pb bb
  apply pin (rw_exact pin (ad_axis w cc))
  rcases rr_square_split w bb cc with eq|neg
  · exact eq
  exact False.elim (pb.2 (ro_proper w pb.1 pc.1 neg).1)

theorem polar_contrast_square_inverse (w : rw_marked Q e o f M D P)
    (cc : am_mul Q e o c c t) (td : am_mul Q e o t d e) (cv : am_mul Q e o c v e) :
    am_mul Q e o v v d := by
  obtain ⟨u,vv,_⟩ := am_total w (ad_axis w (am_reverse w cv)) v
  have tu := aq_quad w cv cv cc vv am_one_left
  have nt := fun h => am_one_live w ((am_zero w td).mpr (.inl h))
  exact am_move w vv am_refl am_refl ((am_cancel w nt tu td).mpr am_refl)

/-- A table with unit origin column and diagonal p² has normalized
    origin amplitude 1/p. -/
theorem polar_contrast_amplitude (w : rw_marked Q e o f M D P)
    (diag : K x x a) (xo : K x o e) (oo : K o o e)
    (pos : ro_positive Q e o p) (pp : am_mul Q e o p p a) (vp : am_mul Q e o v p e) :
    Amplitude Q e o K x o v :=
  ⟨p,e,p,e,⟨a,diag,pos,pp⟩,⟨e,oo,ro_unit w,am_one_left⟩,
    am_one_right w (ad_axis w pp),xo,vp⟩

/-- The recovered C itself is the positive normalized amplitude of the
    signed affine pairing before the two cubic kernel readings. -/
theorem polar_contrast_origin (w : rw_marked Q e o f M D P)
    (diag : hs_pair Q e o sign e x e x d) (pc : ro_positive Q e o c)
    (cc : am_mul Q e o c c t) (td : am_mul Q e o t d e) :
    Amplitude Q e o (fun i j => hs_pair Q e o sign e i e j) x o c ∧
      NormAt Q e o c t := by
  obtain ⟨v,_,_,_,cv,_,_⟩ := am_inverse w (ad_axis w cc) pc.2
  exact ⟨polar_contrast_amplitude (K:=fun i j => hs_pair Q e o sign e i e j)
    w diag (radial_origin w sign x).1 (radial_origin w sign o).1
    (inverse_positive w pc cv) (polar_contrast_square_inverse w cc td cv) cv,
    ⟨c,ro_self w pc.1,cc⟩⟩

#print axioms polar_contrast_scale
#print axioms polar_contrast_square_inverse
#print axioms polar_contrast_amplitude
#print axioms polar_contrast_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
