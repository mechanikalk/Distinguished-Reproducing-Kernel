import TrackBarrier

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- A least upper bound requires two independent conclusions from the
    orbit argument. The counting rows have no upper bound and the
    particular fixed row is available. -/
theorem trq_sup_iff (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d) :
    cq_lub Q e o (trq_orbit Q e o d) s ↔
      tr_free Q e o ∧ ro_positive Q e o s ∧ cq_cube Q e o s d := by
  constructor
  · intro lub
    exact ⟨(trq_thin_iff w ee).mp (trq_lub_thin w ee lub),trq_limit w ee lub⟩
  rintro ⟨free,ps,sd⟩
  have l := (cq_lub_iff w (trq_two w ee)).mpr ⟨ps,sd⟩
  exact ⟨(trq_profile w ee free).mpr l.1,
    fun _ t => l.2 _ ((trq_profile w ee free).mp t)⟩

/-- For the version which supplies an iterate beyond every smaller
    real row the corresponding mark bound also supplies a witness. -/
theorem trq_approach_iff (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d) :
    trq_approach Q e o d s ↔
      tr_marks Q e o ∧ ro_positive Q e o s ∧ cq_cube Q e o s d := by
  constructor
  · intro h
    exact ⟨(trq_fine_iff w ee).mp (trq_approx_fine w ee h),trq_limit w ee (trq_approx_lub h)⟩
  rintro ⟨m,ps,sd⟩
  refine ⟨((trq_sup_iff w ee).mpr ⟨trq_no_cap w m,ps,sd⟩).1,?_⟩
  intro b sb bs
  rcases ro_total w sb am_star_one with r|l|g
  · obtain ⟨y,ey⟩ := trm_next w (trq_two w ee) (ro_unit w)
    exact ⟨y,trq_push trq_first ey,ro_lt_rows w ((trq_grow w ee trq_first).2.2 _ ey) (am_rev r) am_refl⟩
  · exact ⟨e,trq_first,l⟩
  have pb := trq_above w (ro_unit w) sb (ro_reverse w g)
  obtain ⟨a,ba⟩ := cq_eval w pb
  exact trq_overtake w ee (trq_marks_fine w ee m) pb ba (cq_strict w pb ps ba sd bs)

/-- A least upper bound, if present, lies strictly beyond every stage. -/
theorem trq_unreached (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (lub : cq_lub Q e o (trq_orbit Q e o d) s) (hx : trq_orbit Q e o d x) :
    ro_less Q e o x s := by
  obtain ⟨px,_,step⟩ := trq_grow w ee hx
  obtain ⟨y,xy⟩ := trm_next w (trq_two w ee) px
  exact trq_lt_le w xy.2.1 (trq_limit w ee lub).1 (step _ xy) (lub.1.2 _ (trq_push hx xy))

/-- Express the two limit criteria using either of the actual tables. -/
theorem trq_columns (w : rw_marked Q e o f M D P) (r : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) :
    ((∃ s, cq_lub Q e o (trq_orbit Q e o d) s) ↔
      tr_free Q e o ∧ ∃ x, K x e d) ∧
    ((∃ s, trq_approach Q e o d s) ↔
      tr_marks Q e o ∧ ∃ x, L x e d) ∧
    ((∃ x, K x e d) ↔ ∃ x, L x e d) := by
  have m := cq_modulus w (trq_two w ee)
  have k := (pz_column w r).trans m
  have l := (pz_partner_column w r).trans m
  refine ⟨?_,?_,k.trans l.symm⟩
  · constructor
    · rintro ⟨s,h⟩
      have t := (trq_sup_iff w ee).mp h
      exact ⟨t.1,k.mpr ⟨s,t.2⟩⟩
    rintro ⟨u,t⟩
    obtain ⟨s,h⟩ := k.mp t
    exact ⟨s,(trq_sup_iff w ee).mpr ⟨u,h⟩⟩
  constructor
  · rintro ⟨s,h⟩
    have t := (trq_approach_iff w ee).mp h
    exact ⟨t.1,l.mpr ⟨s,t.2⟩⟩
  rintro ⟨u,t⟩
  obtain ⟨s,h⟩ := l.mp t
  exact ⟨s,(trq_approach_iff w ee).mpr ⟨u,h⟩⟩

#print axioms trq_sup_iff
#print axioms trq_approach_iff
#print axioms trq_unreached
#print axioms trq_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
