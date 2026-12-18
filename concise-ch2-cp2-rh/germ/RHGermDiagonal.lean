import RHGermExpansion


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The two diagonal evaluations, metric and first response use
    the same m. The square root only needs to exist. -/
theorem germ_diagonal (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∀ (sign : Bool) x, (sign = false → rball Q e o x) →
    ∃ d q t a m s i, hs_pair Q e o sign e x e x d ∧ hs_read Q e o sign e x e o q t ∧
      IntrinsicSum Q q t e ∧ am_mul Q e o s s i ∧ hs_sign Q o sign i q ∧
      hs_cube Q e o t m ∧ hs_cube Q e o d a ∧ am_mul Q e o a m e ∧
      PlaneDet Q e o f (ChartMetric Q e o sign x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o sign x x) m ∧
      (sign = true → K x x a) ∧ (sign = false → L x x m) ∧
    ∃ g b k, IntrinsicSum Q m g e ∧ hs_sign Q o sign g b ∧ am_mul Q e o i i k ∧
    ∀ W, Aligned Q e W → ∃ h j l E u a F N,
      am_mul Q e o g g h ∧ am_mul Q e o h W j ∧ IntrinsicSum Q b j l ∧
      IntrinsicSum Q E E l ∧ IntrinsicSum Q s s u ∧ am_mul Q e o u u a ∧
      IntrinsicSum Q l l F ∧ IntrinsicSum Q F F N ∧
      ∀ A, Aligned Q e A → ∃ y R J D V z, am_mul Q e o k A y ∧ IntrinsicSum Q a y R ∧
        IntrinsicSum Q R R J ∧ IntrinsicSum Q J R D ∧ Aligned Q e V ∧
        am_mul Q e o k V z ∧ IntrinsicSum Q N z D := by
  intro sign x inside
  obtain ⟨d,diag⟩ := hs_total w sign am_unit am_unit x x
  have pd : ro_positive Q e o d := by
    cases sign with
    | true => exact compact_positive w diag
    | false => exact (hs_ball w diag).mp (inside rfl)
  obtain ⟨q,t,read⟩ := radial_exists w (fun z => pd.2 (hs_unique w diag z))
  obtain ⟨n,j,xx,nj,ej⟩ := (hs_affine w).mp diag
  obtain ⟨_,qt,dt,dq⟩ := (zonal_coordinate w xx nj ej).mp read
  have td := am_reverse w dt
  obtain ⟨i,tn,_⟩ := am_total w (ad_axis w td) n
  obtain ⟨_,tj,_⟩ := am_total w (ad_axis w td) j
  have tq := am_move w tj am_refl am_refl (am_rev (am_assoc w td dq am_one_left tj))
  have iq := hs_sign_scale w nj tn tq
  obtain ⟨s,_,ss⟩ := ro_product w (inverse_positive w pd dt).1 (ro_diag w xx) tn
  obtain ⟨m,tm,_⟩ := denominator_cube w (ad_axis w td)
  obtain ⟨a,da,_⟩ := denominator_cube w (hs_axis w diag)
  have am := zonal_cube_inverse w dt da tm
  refine ⟨d,q,t,a,m,s,i,diag,read,qt,ss,iq,tm,da,am,
    (zonal_metric_iff w read).mpr tm,(zonal_response_iff w read).mpr tm,?_,?_,
    germ_expansion w ss iq qt tm⟩
  · rintro rfl
    exact (k' _ _ _).mpr ((hs_compact w).mpr ⟨d,diag,da⟩)
  · rintro rfl
    exact (l' _ _ _).mpr ((hs_partner w).mpr ⟨d,a,diag,da,.inr am⟩)

#print axioms germ_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
