import FplCubicRecovery

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {H : X → Y → Prop}
variable {e o j : X} {E O J : Y}

/-- Every diagonal can be completed to an internal count by a second diagonal.
    The same statement is required at every representative of the blank row. -/
def cc_bounded (Q : X → X → Prop) (e : X) : Prop :=
  ∀ o, Origin Q o → ∀ u x, ap_value Q e o u u x →
    ∃ j v y, rc_count Q e o j ∧ ap_value Q e o v v y ∧ IntrinsicSum Q x y j

/-- Repeated addition of the mark commutes with a contact correspondence. -/
theorem cc_count_push (d : Bridge Q R H) (de : H e E) (dz : H o O) (dj : H j J)
    (h : rc_count Q e o j) : rc_count R E O J := by
  refine rc_induct h (fun a => ∀ A, H a A → rc_count R E O A) ?_ ?_ J dj
  · exact fun _ z _ da => rc_null ((ir_push_row d da dz).mp z)
  intro a b _ ih s B db
  obtain ⟨A,da⟩ := d.left a
  exact rc_succ (ih A da) ((ir_carry_sum d da de db).mp s)

theorem cc_bound_push (d : Bridge Q R H) (de : H e E) (bound : cc_bounded Q e) :
    cc_bounded R E := by
  intro O blank U A uu
  obtain ⟨o,dz⟩ := d.right O
  have zero : Origin Q o := by
    intro t hit
    obtain ⟨T,dt⟩ := d.left t
    exact blank T ((d.edge dz dt).mp hit)
  obtain ⟨u,du⟩ := d.right U
  obtain ⟨a,da⟩ := d.right A
  obtain ⟨j,v,b,hj,vv,s⟩ := bound o zero u a ((un_value d de dz du du da).mpr uu)
  obtain ⟨J,dj⟩ := d.left j
  obtain ⟨V,dv⟩ := d.left v
  obtain ⟨B,db⟩ := d.left b
  exact ⟨J,V,B,cc_count_push d de dz dj hj,(un_value d de dz dv dv db).mp vv,
    (ir_carry_sum d da db dj).mp s⟩

/-- A difference in diagonal boundedness excludes every marked change of coordinates. -/
theorem cc_bound_iff (d : Bridge Q R H) (de : H e E) :
    cc_bounded Q e ↔ cc_bounded R E :=
  ⟨cc_bound_push d de,cc_bound_push d.flip de⟩

#print axioms cc_bounded
#print axioms cc_count_push
#print axioms cc_bound_push
#print axioms cc_bound_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
