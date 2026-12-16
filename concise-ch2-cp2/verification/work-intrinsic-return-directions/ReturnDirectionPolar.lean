import ReturnDirectionTransfer
import ReturnDirectionQuarter


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}

/-- The sign switch changes incidence but only permutes its columns.
    Use both directions of the permutation at once, without choosing
    an inverse function. -/
theorem dr_polar (du : Partners K L e f o) (x y : X) :
    (Origin (Links K) x ↔ Origin (Links L) x) ∧
    (Radial (Links K) x y ↔ Radial (Links L) x y) ∧
    (SameRow (Links K) x y ↔ SameRow (Links L) x y) := by
  have inv := (sum_laws (datum_returns_at du.1).spine).inverse
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro no z hit
    obtain ⟨_,neg,_⟩ := inv z
    exact no _ ((sh_col du neg x).mp hit)
  · intro no z hit
    obtain ⟨_,_,neg⟩ := inv z
    exact no _ ((sh_col du neg x).mpr hit)
  · rintro (eq|no)
    · exact .inl eq
    right
    rintro ⟨z,xz,yz⟩
    obtain ⟨_,neg,_⟩ := inv z
    exact no ⟨_,(sh_col du neg x).mp xz,(sh_col du neg y).mp yz⟩
  · rintro (eq|no)
    · exact .inl eq
    right
    rintro ⟨z,xz,yz⟩
    obtain ⟨_,_,neg⟩ := inv z
    exact no ⟨_,(sh_col du neg x).mpr xz,(sh_col du neg y).mpr yz⟩
  · intro same z
    obtain ⟨_,neg,_⟩ := inv z
    exact (sh_col du neg x).trans ((same _).trans (sh_col du neg y).symm)
  intro same z
  obtain ⟨_,_,neg⟩ := inv z
  exact (sh_col du neg x).symm.trans ((same _).trans (sh_col du neg y))

theorem dr_polar_dir (du : Partners K L e f o) :
    dr_invariant (Links K) M ↔ dr_invariant (Links L) M :=
  exists_congr fun x => exists_congr fun y =>
    and_congr (not_congr (dr_polar du x y).1) (and_congr Iff.rfl
      (exists_congr fun z => and_congr (dr_polar du x z).2.1 (dr_polar du z y).2.2))

theorem dr_polar_test (du : Partners K L e f o) : dr_spectral K ↔ dr_spectral L :=
  ⟨fun h M N p => (dr_polar_dir du).mp (h M N ((dr_partners du).mpr p)),
   fun h M N p => (dr_polar_dir du).mpr (h M N ((dr_partners du).mp p))⟩

/-- Neither the trial's marks nor the compact sign occurs in the
    direction condition. Here it is applied on the partner alone. -/
theorem dr_thermal (du : Partners K L e f o) :
    dr_spectral L ↔ cl_identity K e ∧
      ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
        ∃ w, Temperature.Response K e f x (2^(k+1)+1) (2^(k+1)) w := by
  have r := datum_returns_at du.1
  exact (dr_polar_test du).symm.trans ((dr_iff r).trans (cl_cycle_ceiling r r.spine.unit))

#print axioms dr_polar
#print axioms dr_polar_dir
#print axioms dr_polar_test
#print axioms dr_thermal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
