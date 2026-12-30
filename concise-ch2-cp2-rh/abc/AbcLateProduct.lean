import AbcLayerLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f r x A B : X}

/-- For each prime take its greatest power in B. Raising that factor
    to r gives exactly the multiplicity required by B^r. -/
theorem abc_late_product (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (BA : rpow_at Q e o B r A)
    (all : ∀ p s a u, CountPrime Q e o p → rpow_at Q e o p s a →
      CountDvd Q e o a B → rpow_at Q e o a r u → CountDvd Q e o u x) :
    CountDvd Q e o A x := by
  apply (multiplicity_order w (abc_power_count w hB BA) (abc_power_live w hB nB BA) hx nx).mpr
  intro p i j hp iA jx
  obtain ⟨s,sB⟩ := tally_exists w (hit_weight w p) hB nB
  obtain ⟨a,ps,aB⟩ := (multiplicity_greatest w hp sB).1
  obtain ⟨u,_,au,_⟩ := rpow_total w (rpow_axis w ps) (rpow_count BA)
  obtain ⟨m,_,sr⟩ := cd_mul w (rpow_count ps) (rpow_count BA)
  have mi := tally_unique w (hit_weight w p) (abc_block_power w sB BA sr) iA
  have pi := abc_power_iterate w ps au (am_move w sr am_refl am_refl mi)
  exact (multiplicity_power_test w hp jx pi).mp (all p s a u hp ps aB au)

#print axioms abc_late_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
