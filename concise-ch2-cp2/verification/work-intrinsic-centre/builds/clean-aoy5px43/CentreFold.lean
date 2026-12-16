import CentreSelection

/- Transport the symmetry test across full reconstruction, and separate
   the two exact-value constraints even in the presence of that test. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}


theorem roots_along (s : OrbitSource K e f o) (t : OrbitSource L e f o)
    (a : Equivalent (Links K) (Links L)) : CentreRoots K ↔ CentreRoots L :=
  (centre_roots_iff s).trans (Iff.trans
    ⟨fun h => move_phase_tests h a, fun h => move_phase_tests h a.reverse⟩
    (centre_roots_iff t).symm)

theorem roots_fold (s : OrbitSource K e f o) :
    CentreRoots K ↔ PhaseDatum (HeightTable K) e f o :=
  (roots_along s s.height_output.source s.height_links).trans (roots_phase_datum s.height_output)

theorem joint_phase_iff : PhaseDatum K e f o ↔
    OrbitSource K e f o ∧ WithinHeight K ∧ FillsHeight K ∧ CentreRoots K := by
  constructor
  · intro d
    have r := datum_returns_at d.1
    have b := r.source.bounds_iff.mpr r
    exact ⟨r.source,b.1,b.2,(roots_phase_datum r).mpr d⟩
  rintro ⟨s,u,l,c⟩
  exact (roots_phase_datum (s.bounds_iff.mp ⟨u,l⟩)).mp c

theorem independent_heights (s : OrbitSource K e f o) (c : CentreRoots K) :
    (∃ L, OrbitSource L e f o ∧ Equivalent (Links K) (Links L) ∧
      Agree (HeightTable K) (HeightTable L) ∧ CentreRoots L ∧
      WithinHeight L ∧ ¬ FillsHeight L ∧ ¬ WholeComparison L ∧ PhaseDatum (HeightTable L) e f o) ∧
    (∃ L, OrbitSource L e f o ∧ Equivalent (Links K) (Links L) ∧
      Agree (HeightTable K) (HeightTable L) ∧ CentreRoots L ∧
      FillsHeight L ∧ ¬ WithinHeight L ∧ ¬ WholeComparison L ∧ PhaseDatum (HeightTable L) e f o) := by
  constructor
  · obtain ⟨L,t,a,l,r⟩ := low_source s.diagonal.tests
    have h := (roots_along s t a).mp c
    exact ⟨L,t,a,s.incidence_same t a,h,l,r,fun w => r (whole_joint_height.mp w).2.2,
      (roots_fold t).mp h⟩
  obtain ⟨L,t,a,l,r⟩ := high_source s.diagonal.tests
  have h := (roots_along s t a).mp c
  exact ⟨L,t,a,s.incidence_same t a,h,l,r,fun w => r (whole_joint_height.mp w).2.1,
    (roots_fold t).mp h⟩

#print axioms roots_along
#print axioms roots_fold
#print axioms joint_phase_iff
#print axioms independent_heights
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
