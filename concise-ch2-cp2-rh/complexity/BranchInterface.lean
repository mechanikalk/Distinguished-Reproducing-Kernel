import BranchRoute

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

/-- Identify both positive-root requests with exactly the earlier
    problem of continuing symmetrically. This works in both directions,
    including the conversion back to whole tables. -/
theorem branch_interface (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
    let hit := fun T : X → X → Prop => ∃ z, T z z
    let row := fun (U : X → X → Prop) a => ∀ j, U e j ↔ Q a j
    (∀ x, ro_positive Q e o x ↔ ∃ R, SameViews Q R ∧ hit R ∧ row R x) ∧
    ∀ x a, (ro_positive Q e o a ∧ am_mul Q e o a a x) ↔
      ∃ R T, SameViews Q R ∧ hit R ∧ row R x ∧ root R T ∧ hit T ∧ row T a := by
  intro root hit row
  have whole (x : X) : ro_positive Q e o x ↔ ∃ R, SameViews Q R ∧ hit R ∧ row R x := by
    constructor
    · intro hx
      have ax := am_star_axis w (ro_self w hx.1)
      obtain ⟨H,J,pair,unit⟩ := (ra_axis w ax).resolve_left hx.2
      obtain ⟨R,s,map,_⟩ := views_table w.1 (repeat_paired.mpr pair)
      have ex := map e x unit
      exact ⟨R,s,(branch_hit w ee s ex).mpr hx.1,ex⟩
    rintro ⟨R,s,h,ex⟩
    exact ⟨(branch_hit w ee s ex).mp h,(branch_action w ee s ex).2.1⟩
  refine ⟨whole,?_⟩
  intro x a
  constructor
  · rintro ⟨ha,aa⟩
    have hx : ro_positive Q e o x := ⟨⟨a,ro_self w ha.1,aa⟩,aq_live w aa ha.2 ha.2⟩
    obtain ⟨R,r,h,ex⟩ := (whole x).mp hx
    obtain ⟨T,s,k,ea⟩ := (whole a).mp ha
    exact ⟨R,T,r,h,ex,⟨s,(branch_root_scale w ee r ex s ea).mpr aa⟩,k,ea⟩
  rintro ⟨R,T,r,_,ex,t,h,ea⟩
  exact ⟨(whole a).mpr ⟨T,t.1,h,ea⟩,(branch_root_scale w ee r ex t.1 ea).mp t.2⟩

/-- Compare the first request with every verified witness, independently
    of which orientation is used for construction. -/
theorem branch_calibration (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
    let fixed := fun T : X → X → Prop => ∀ i j, T i j ↔ T j i
    let hit := fun T : X → X → Prop => ∃ z, T z z
    let good := fun U => fixed U → hit U
    let row := fun (U : X → X → Prop) a => ∀ j, U e j ↔ Q a j
    ∀ R T, SameViews Q R → root R T → ∀ x a, row R x → row T a →
      ∀ b r y, ap_value Q e o x x b → ro_positive Q e o r → am_mul Q e o r r b →
        IntrinsicSum Q x r y →
        ap_value Q e o a a r ∧ ((¬ SameRow Q y o) ↔ good R) ∧
        ∀ z p, am_star Q e o y z → IntrinsicSum Q y z p →
          (∃ q, am_mul Q e o y y q ∧ am_mul Q e o x p q) ∧
          (∃ c, ap_value Q e o y y c ∧ am_mul Q e o p r c) ∧
          (¬ SameRow Q y o → ro_positive Q e o p) := by
  intro root fixed hit good row R T s rt x a ex ea b r y xx hr rr xr
  obtain ⟨ax,live,_⟩ := branch_action w ee s ex
  have aa := (branch_root_scale w ee s ex rt.1 ea).mp rt.2
  obtain ⟨c,ac,_⟩ := ap_total w a a
  have cc := branch_diag_square w aa ac xx
  have nz : ¬ SameRow Q c o := by
    intro co
    have az := (am_is_zero w).mp (aq_null w (ap_compat w ac am_refl am_refl co))
    exact live ((am_zero w aa).mpr (.inl az))
  have cr := branch_positive_eq w ⟨ro_diag w ac,nz⟩ hr cc rr am_refl
  have sym := branch_symmetric w ee s ex
  have diag := branch_hit w ee s ex
  refine ⟨ap_compat w ac am_refl am_refl cr,?_,fun _ _ => branch_balance w ax xx hr rr xr⟩
  exact (branch_regular w live xx hr rr xr).trans
    ⟨fun h hs => diag.mpr (h (sym.mp hs)),fun g h => diag.mp (g (sym.mpr h))⟩

#print axioms branch_interface
#print axioms branch_calibration
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
