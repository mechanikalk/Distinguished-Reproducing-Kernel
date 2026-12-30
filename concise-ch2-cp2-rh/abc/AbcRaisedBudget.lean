import AbcRaisedHeight

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c q z t v k x d y u j l p r s : X}

/-- For j = kd + t, the extra q in q^(j+1) satisfies
    c^(kd) q ≤ c^j. Multiplying by q^j gives the comparison at cq. -/
theorem abc_raised_budget (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (cq : am_mul Q e o c q z) (ct : rpow_at Q e o c t v)
    (qv : Within Q e o q v) (ck : rpow_at Q e o c k x)
    (xd : rpow_at Q e o x d y) (kd : am_mul Q e o k d u)
    (ut : IntrinsicSum Q u t j) (jl : IntrinsicSum Q j e l)
    (ql : rpow_at Q e o q l p) (yp : am_mul Q e o y p r)
    (zj : rpow_at Q e o z j s) : Within Q e o r s := by
  have cu := abc_power_iterate w ck xd kd
  have hy := abc_power_count w hc cu
  obtain ⟨A,cj,_⟩ := abc_power w hc nc (rpow_count zj)
  obtain ⟨B,qj,hB,_⟩ := abc_power w hq nq (rpow_count zj)
  obtain ⟨g,hg,yq⟩ := cd_mul w hy hq
  have yv := (rpow_add_iff w cu ct ut).mp cj
  have gA := abc_mul_mono w hy (abc_power_count w hc ct) (abc_within_self w y) qv yq yv
  have gB := am_compose w yq ((rpow_step w qj jl).mp ql) yp
  exact abc_mul_mono w hg hB gA (abc_within_self w B) gB ((rpow_product w cq cj qj).mp zj)

#print axioms abc_raised_budget
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
