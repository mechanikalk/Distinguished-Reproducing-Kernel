import RHChartLift
import RHFrameReturn
import RHAutomorphyRead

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- Read the scalar coordinate by comparing with the origin lift. -/
theorem carrier_read (w : rw_marked Q e o f M D P) (sign : Bool) (ra : Aligned Q e a) (x : X) :
    hs_pair Q e o sign a x e o a := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine ⟨e,a,o,o,am_star_one,am_one_right w ra,ap_null w (ra_origin w) x,?_,(zero a).2⟩
  cases sign
  · exact (zero o).1
  exact am_refl

/-- If the affine part has no missing input, a zero first coordinate
    in the image must have come from a zero first coordinate. -/
theorem infinity_preimage (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (full : ∀ x, ∃ u, ChartPart Q e o R x u)
    (ra : Aligned Q e A.1) (h : R A U) (z : SameRow Q U.1 o) : SameRow Q A.1 o := by
  rcases ro_cases w A.1 with eq|live
  · exact eq
  obtain ⟨x,ax⟩ := divide_vector w ra live A.2
  obtain ⟨V,g⟩ := all (e,x) am_unit
  have s : hs_smul Q e o A.1 (e,x) A := ⟨am_one_right w ra,ax⟩
  have t := (hs_preserving_rigid w law all).2.2.2 _ _ _ _ A.1 A.1 am_unit g h am_refl s
  exact False.elim (((lift_iff w law all g).mp (full x))
    (((am_zero w t.1).mp z).resolve_left live))

/-- Coverage is derived by rigidity. Pulling back (0,U₂), where U is
    the image of the origin, forces U₂ to be orthogonal to itself. -/
theorem full_fixes_origin (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (full : ∀ x, ∃ u, ChartPart Q e o R x u) : ChartPart Q e o R o o := by
  obtain ⟨U,g⟩ := all (e,o) am_unit
  obtain ⟨A,ra,V,h,z,v⟩ := (hs_preserving_rigid w law all).1 (o,U.2) (am_null w)
  have a0 := infinity_preimage w law all full ra h z
  have ao := (hs_zero w (carrier_read w sign ra A.2)).mp a0
  have hit : hs_pair Q e o sign o U.2 U.1 U.2 o :=
    hs_move w ((law h g o).mp ao) z v am_refl am_refl
  obtain ⟨_,_,b,c,_,op,diag,bc,pc⟩ := hit
  have p0 := (am_zero w op).mpr (.inl am_refl)
  have c0 := (an_group w).cancel ((ag_rows w p0 am_refl am_refl).mp pc)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1 am_refl
  have u0 := (ah_anisotropic w diag).mp ((hs_sign_zero w bc).mp c0)
  have ru := lift_image_axis w law am_unit g
  exact ⟨U.1,(lift_iff w law all g).mp (full o),U,g,am_one_right w ru,
    am_move w (am_zero_right w ru) am_refl am_refl (am_rev u0)⟩

/-- A fixed projective origin leaves just one unit phase on the whole chart. -/
theorem fixed_phase (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (hit : ChartLift Q e o R o o i) :
    NormAt Q e o i e ∧ (∀ x, ∃ y, ChartLift Q e o R x y i) ∧
    ∀ x y j, ChartLift Q e o R x y j → SameRow Q j i := by
  have ri := chart_factor_axis w hit
  obtain ⟨ni,U,h,s⟩ := hit
  obtain ⟨j,rj,ij,_⟩ := am_star_total w ri
  have nj : ¬ SameRow Q j o := fun z => ni ((aq_star_zero w ij).mp z)
  have comp {x : X} {V : X × X} (g : R (e,x) V) : am_mul Q e o V.1 j e := by
    have rv := lift_image_axis w law am_unit g
    obtain ⟨a,vj,_⟩ := am_total w rv j
    have vu := hs_second w (carrier_read w sign rv V.2) ij s.1 s.2 (aq_comm w vj rj)
    have ve := (law g h e).mp (radial_origin w sign x).1
    exact am_move w vj am_refl am_refl (hs_unique w vu ve)
  have norm := am_move w (comp h) (am_rev (lift_first w s)) am_refl am_refl
  have same {x : X} {V : X × X} (g : R (e,x) V) : SameRow Q V.1 i :=
    (am_cancel w nj (am_reverse w (comp g)) (am_reverse w norm)).mpr am_refl
  refine ⟨⟨j,ij,norm⟩,?_,?_⟩
  · intro x
    obtain ⟨V,g⟩ := all (e,x) am_unit
    obtain ⟨y,iy⟩ := divide_vector w ri ni V.2
    exact ⟨y,ni,V,g,am_move w (am_one_right w ri) am_refl am_refl (am_rev (same g)),iy⟩
  rintro _ _ _ ⟨_,_,g,t⟩
  exact am_trans (lift_first w t) (same g)

#print axioms carrier_read
#print axioms infinity_preimage
#print axioms full_fixes_origin
#print axioms fixed_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
