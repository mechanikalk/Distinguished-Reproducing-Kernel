import ThermalFactorRecover

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Every pair of allowed representatives actually realizes both ratios.
    The seed and the two steps use one recovered unit. -/
theorem thermal_factor_build (w : rw_marked Q e o f M D P)
    {allow : X → Prop} (two : IntrinsicSum Q e e r)
    (hx : ∃ z, hs_pair Q e o true e z e z x)
    (hy : ∃ z, hs_pair Q e o true e z e z y)
    (xy : IntrinsicSum Q x y E) (prod : am_mul Q e o x y N)
    (first : ShiftFit Q e o e E N A) (second : ShiftFit Q e o r E N B)
    (nr : SameRow Q n r) (aa : allow a) (ab : allow b)
    (ax : SameRow Q a x) (by' : SameRow Q b y) :
    ShellProduct Q e o allow n A B := by
  obtain ⟨u,v,i,sa,ex,xx,ei,ru,rv⟩ := thermal_factor_lift w hx ax
  obtain ⟨p,q,j,sb,ey,yy,ej,rp,rq⟩ := thermal_factor_lift w hy by'
  obtain ⟨h,up,_⟩ := am_total w ru p
  obtain ⟨k,vq,_⟩ := am_total w rv q
  have ha := thermal_factor_same w
    (thermal_fit_product w xy prod am_one_left ex am_one_left ey up) first
  have kb := thermal_factor_same w (thermal_fit_product w xy prod
    (thermal_twice w two xx) ei (thermal_twice w two yy) ej vq) second
  intro R base step
  have oe : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  have start := base o e e am_refl am_refl am_refl
  have one := step o e e e p q b p q start oe ab sb (am_one_right w rp) (am_one_right w rq)
  exact step e n p q A B a u v one ((ag_rows w am_refl am_refl nr).mpr two) aa sa
    (am_move w up am_refl am_refl ha) (am_move w vq am_refl am_refl kb)

/-- Test every restriction on the names that can appear in a product.
    It can reproduce both readings exactly when the length is two
    and it admits a representative of each measured row. -/
theorem thermal_factor_iff (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r)
    (hx : ∃ z, hs_pair Q e o true e z e z x)
    (hy : ∃ z, hs_pair Q e o true e z e z y)
    (xy : IntrinsicSum Q x y E) (prod : am_mul Q e o x y N)
    (first : ShiftFit Q e o e E N A) (second : ShiftFit Q e o r E N B) :
    ∀ allow n, ShellProduct Q e o allow n A B ↔ SameRow Q n r ∧
      (∃ a, allow a ∧ SameRow Q a x) ∧ (∃ b, allow b ∧ SameRow Q b y) := by
  intro allow n
  constructor
  · intro run
    have pn := ro_times w (thermal_factor_axis w hx).1 (thermal_factor_axis w hy).1 prod
    obtain ⟨nr,pair⟩ := thermal_factor_count w two hx hy xy pn first second run
    exact ⟨nr,thermal_factor_recover w two xy prod first second pair⟩
  rintro ⟨nr,⟨a,aa,ax⟩,b,ab,by'⟩
  exact thermal_factor_build w two hx hy xy prod first second nr aa ab ax by'

#print axioms thermal_factor_build
#print axioms thermal_factor_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
