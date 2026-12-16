import ReturnEntryDatum
import ReturnEntryKernel
import ReturnTransverseLabEntries
import ReturnTransverseLabCentral
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.TransverseLab
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

variable {F : Type} [Skew F]

variable {x y u v : Pt F}

/-- The readings of a cell recover its entire Hermitian value. -/
theorem entry_equal : ent_same Q x y u v ↔ h x y = h u v :=
  entry_agreement

/-- The reference-row coordinate is the adjoint of the comparison. -/
theorem entry_kernel {t : Pt F} :
    ent_kernel Q pe x y t ↔ Radial Q pe t ∧ t.1=(h x y)⁎ := by
  apply and_congr Iff.rfl
  apply entry_equal.trans
  constructor
  · intro eq
    rw [eq,h_sym,h_e]
  intro eq
  rw [← h_sym t pe,h_e,eq,cjJ]

theorem entry_commutative :
    ent_datum (Q (F:=F)) ↔ ∀ a b : F, a*b=b*a :=
  ent_iff.trans (pmx_contact_iff.trans contact_iff_commutative)

/-- Preserving one directed comparison suffices when the scalar
multiplication and adjoint satisfy the skew plane laws. -/
theorem entry_one_implies (directed : ¬ ent_same Q x y y x)
    (keep : ∀ A B, pmv_pair Q A B → ∀ u v, A x u → B y v → ent_same Q x y u v) :
    ent_datum (Q (F:=F)) := by
  have nonreal : h x y ≠ (h x y)⁎ :=
    fun eq => directed (entry_equal.mpr (eq.trans (h_sym x y)))
  have central : ∀ a : F, a * h x y = h x y * a :=
    entry_central.mp (fun A B p u v xu yv P J m => (keep A B p u v xu yv P J m).mp)
  exact entry_commutative.mpr (central_nonreal central nonreal)

/-- In this class one asymmetric cell invariant under all paired
actions is equivalent to exact return of the entire table. -/
theorem entry_single :
    ent_datum (Q (F:=F)) ↔
      ∃ x y : Pt F, ¬ ent_same Q x y y x ∧
        ∀ A B, pmv_pair Q A B → ∀ u v, A x u → B y v → ent_same Q x y u v := by
  constructor
  · intro ok
    obtain ⟨y,ne⟩ := ent_directed (contact_base (F:=F)) no_fixed
    exact ⟨pe,y,ne,fun _ _ p _ _ eu yv => ent_all ok p eu yv⟩
  rintro ⟨x,y,ne,keep⟩
  exact entry_one_implies ne keep

#print axioms entry_equal
#print axioms entry_kernel
#print axioms entry_commutative
#print axioms entry_one_implies
#print axioms entry_single
end Concise.TransverseLab
