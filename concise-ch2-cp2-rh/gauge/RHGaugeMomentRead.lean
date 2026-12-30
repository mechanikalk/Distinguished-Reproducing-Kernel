import RHGaugeMoment
import RHPolarAngularParts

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

variable {g h : X} {U V W Z : X × X}
variable {A B : (X × X) → (X × X) → Prop} {R : X → X → Prop}

/-- With one representative of the action fixed, the skew identity
    already makes the moment independent of all other output names. -/
theorem gauge_moment_at (w : rw_marked Q e o f M D P)
    (sk : GaugeSkew Q e o sign A) (uv : A U V)
    (uu : hs_form Q e o sign U U d) (vu : hs_form Q e o sign V U a) :
    GaugeMoment Q e o sign i A U m ↔
      ¬ SameRow Q d o ∧ ∃ b, am_mul Q e o i a b ∧ am_mul Q e o m d b := by
  constructor
  · rintro ⟨W,c,p,b,uw,cc,nc,wu,ip,mc⟩
    obtain ⟨q,_,aq,_⟩ := am_star_total w (hs_axis w vu)
    have rev := hs_swap w vu aq
    have pa := an_unique w (an_swap w (sk _ _ _ _ _ _ uw uv wu rev))
      (an_swap w (sk _ _ _ _ _ _ uv uv vu rev))
    have cd := hs_unique w cc uu
    exact ⟨fun h => nc (am_trans cd h),b,am_move w ip am_refl pa am_refl,
      am_move w mc am_refl cd am_refl⟩
  rintro ⟨nd,b,ia,md⟩
  exact ⟨V,d,a,b,uv,uu,nd,vu,ia,md⟩

/-- The moment of a skew generator is fixed under the scalar adjoint. -/
theorem gauge_moment_real (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (sk : GaugeSkew Q e o sign A) (read : GaugeMoment Q e o sign i A U m) :
    am_star Q e o m m := by
  obtain ⟨V,d,a,b,uv,uu,nd,vu,ia,md⟩ := read
  obtain ⟨q,_,aq,_⟩ := am_star_total w (hs_axis w vu)
  have neg := sk _ _ _ _ _ _ uv uv vu (hs_swap w vu aq)
  obtain ⟨t,st,it⟩ := (polar_angular_imaginary w hi aq).mp neg
  obtain ⟨n,en,ii⟩ := hi
  have nt := am_compose w ii it ia
  have sb := ac_star_product w (ro_difference w am_star_one am_star_zero en) st nt nt
  obtain ⟨p,_,mp,_⟩ := am_star_total w (ad_axis w md)
  obtain ⟨c,pd,_⟩ := am_total w (am_star_axis w (am_star_rev w mp)) d
  have cb := am_star_congr w (ac_star_product w mp (hs_adjoint w uu uu) md pd) sb am_refl
  have rd := hs_axis w uu
  have pm := (am_cancel w nd (aq_comm w pd rd) (aq_comm w md rd)).mpr cb
  exact am_star_move w mp am_refl pm

theorem gauge_moment_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sk : GaugeSkew Q e o sign A) (one : GaugeMoment Q e o sign i A U m)
    (two : GaugeMoment Q e o sign i A U n) : m = n := by
  obtain ⟨V,d,a,b,uv,uu,nd,vu,ia,md⟩ := one
  obtain ⟨_,c,ic,nd'⟩ := (gauge_moment_at w sk uv uu vu).mp two
  have rd := hs_axis w uu
  exact pin (rw_exact pin (ad_axis w nd'))
    ((am_cancel w nd (aq_comm w md rd) (aq_comm w nd' rd)).mpr (am_congr w ia ic am_refl am_refl))

/-- No choice of root or division convention is needed for the ratio. -/
theorem gauge_moment_exists (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (sk : GaugeSkew Q e o sign A)
    (uv : A U V) (rv : Aligned Q e V.1)
    (uu : hs_form Q e o sign U U d) (nd : ¬ SameRow Q d o) :
    ∃ m, am_star Q e o m m ∧ ∀ z, GaugeMoment Q e o sign i A U z ↔ z = m := by
  obtain ⟨a,vu⟩ := hs_total w sign rv (hs_args w uu).1 V.2 U.2
  obtain ⟨b,ia,_⟩ := am_total w (turn_axis w hi) a
  obtain ⟨m,md⟩ := ap_divide w (hs_axis w uu) (am_closed w ia (hs_axis w vu)) nd
  have read : GaugeMoment Q e o sign i A U m := ⟨V,d,a,b,uv,uu,nd,vu,ia,md⟩
  refine ⟨m,gauge_moment_real w hi sk read,?_⟩
  intro z
  exact ⟨fun h => gauge_moment_unique w pin sk h read,fun h => h.symm ▸ read⟩

#print axioms gauge_moment_at
#print axioms gauge_moment_real
#print axioms gauge_moment_unique
#print axioms gauge_moment_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
