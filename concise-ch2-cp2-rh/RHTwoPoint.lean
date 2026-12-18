import RHTableGap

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
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Exactly the closed disk occurs as a compact entry between unit
    homogeneous vectors. Includes zero and the entire boundary. -/
theorem compact_packet (w : rw_marked Q e o f M D P)
    (aa : NormAt Q e o a n) :
    (∃ g, IntrinsicSum Q n g e ∧ ro_real_square Q e o g) ↔
      ∃ b x c y, hs_pair Q e o true b x b x e ∧ hs_pair Q e o true c y c y e ∧
        hs_pair Q e o true b x c y a := by
  constructor
  · intro gap
    obtain ⟨x,xx,xy⟩ := (compact_disk w (by obtain ⟨_,st,_⟩ := aa; exact am_star_axis w st) aa).mp gap
    have one : hs_pair Q e o true e o e o e :=
      ⟨e,e,o,o,am_star_one,am_one_left,ap_zero w o,am_refl,
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2⟩
    exact ⟨a,x,e,o,xx,one,xy⟩
  rintro ⟨b,x,c,y,xx,yy,xy⟩
  obtain ⟨v,av,prod⟩ := aa
  obtain ⟨g,ng,nn,_⟩ := form_cauchy w xx yy (am_one_live w) xy (hs_swap w xy av) am_one_left prod
  exact ⟨g,ng,nn⟩

/-- A single unit multiplier relates two entries exactly when their
    squared moduli agree. Division is needed only off the zero row. -/
theorem unit_orbit (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (an' : NormAt Q e o a n) (bm : NormAt Q e o b m) :
    (∃ u, NormAt Q e o u e ∧ am_mul Q e o u a b) ↔ n = m := by
  have rn := (norm_pair_axis w an').1
  have rm := (norm_pair_axis w bm).1
  constructor
  · rintro ⟨u,unit,ua⟩
    exact pin (rw_exact pin rm) (am_congr w am_one_left (norm_mul w unit an' ua bm) am_refl am_refl)
  rintro eq
  subst m
  rcases ro_cases w n with no|nn
  · have ab := am_trans ((norm_zero w an').mp no) (am_rev ((norm_zero w bm).mp no))
    exact ⟨e,⟨e,am_star_one,am_one_left⟩,am_move w am_one_left am_refl am_refl ab⟩
  have ra : Aligned Q e a := by obtain ⟨_,st,_⟩ := an'; exact am_star_axis w st
  have rb : Aligned Q e b := by obtain ⟨_,st,_⟩ := bm; exact am_star_axis w st
  obtain ⟨u,ua⟩ := ap_divide w ra rb (fun z => nn ((norm_zero w an').mpr z))
  obtain ⟨k,uk⟩ := scalar_norm w (ad_axis w ua)
  have nk := norm_mul w an' uk (aq_comm w ua ra) bm
  have ke := (am_cancel w nn nk (am_one_right w rn)).mpr am_refl
  obtain ⟨v,uv,prod⟩ := uk
  exact ⟨u,⟨v,uv,am_move w prod am_refl am_refl ke⟩,ua⟩

/-- Multiplying the first unit representative by the recovered phase
    leaves the diagonal fixed and changes just the chosen mixed entry. -/
theorem gauge_packet (w : rw_marked Q e o f M D P)
    (unit : NormAt Q e o u e) (ua : am_mul Q e o u a b)
    (xx : hs_pair Q e o sign c x c x e) (xy : hs_pair Q e o sign c x d y a) :
    ∃ i z, hs_smul Q e o u (c,x) (i,z) ∧ hs_pair Q e o sign i z i z e ∧
      hs_pair Q e o sign i z d y b := by
  obtain ⟨v,uv,prod⟩ := unit
  have ru := ad_axis w ua
  obtain ⟨i,ui,_⟩ := am_total w ru c
  obtain ⟨z,uz,_⟩ := am_total w ru x
  have left := hs_first w xx ui uz (am_one_right w ru)
  exact ⟨i,z,⟨ui,uz⟩,hs_second w left uv ui uz (am_reverse w prod),hs_first w xy ui uz ua⟩

#print axioms compact_packet
#print axioms unit_orbit
#print axioms gauge_packet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
