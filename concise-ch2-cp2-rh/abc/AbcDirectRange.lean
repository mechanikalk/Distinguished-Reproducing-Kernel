import AbcDirectData
import AbcDirectLight

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k N : X}

/-- Choose N^(k+1) before choosing a triple or a degree.
    This coefficient works at every d ≥ k+1 with U ≤ Nr. -/
theorem abc_direct_range (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hN : rc_count Q e o N) (nN : ¬ SameRow Q N o) :
    ∃ l I, IntrinsicSum Q k e l ∧ rpow_at Q e o N l I ∧ rc_count Q e o I ∧
      (¬ SameRow Q I o) ∧ ∀ a b c n r d x y z m s q U T,
        AbcPoint Q e o a b c n r → (¬ SameRow Q d o) →
        AbcDirectData Q e o a b c d x y z m s q U → Within Q e o l d →
        am_mul Q e o N r T → Within Q e o U T → AbcEstimate Q e o z s k I := by
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨I,Nl,hI,nI,_⟩ := abc_power w hN nN (rc_succ hk kl)
  refine ⟨l,I,kl,Nl,hI,nI,?_⟩
  intro a b c n r d x y z m s q U T base nd data ld Nr small
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w base
  obtain ⟨hz,_,_,_,hs,_⟩ := abc_positive w data.2.1
  have cz := data.1.2.1
  obtain ⟨V,hV,cU⟩ := cd_mul w hc data.1.2.2.2.1
  obtain ⟨W,_,sV⟩ := cd_mul w hs hV
  obtain ⟨R,hR,rz⟩ := cd_mul w hr hz
  obtain ⟨S,_,dR⟩ := cd_mul w (rpow_count cz) hR
  have RW := (abc_direct_compare w base nd data cU sV rz dR).1
  exact abc_direct_light w hc nc cz hs hN hr nr cU sV rz RW Nr small kl ld Nl

#print axioms abc_direct_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
