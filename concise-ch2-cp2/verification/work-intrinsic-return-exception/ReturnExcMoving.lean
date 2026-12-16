import ReturnExcProjection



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


/-- If the reference moves, the only row fixed by every paired motion
    is the exception. An isolated loop there would force every neighbor
    of the reference to detect its entire row on a single projection. -/
theorem ex_moving (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e)
    (axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (fixed : rb_still Q o) (move : ¬ rb_still Q e) : Origin Q o := by
  obtain ⟨f,nf,q⟩ := sx_live (ex_live_e sym step) ret
  obtain ⟨m,oe,alt⟩ := step
  obtain ⟨b,bf⟩ := m.onto f
  have be := (alt _ _ bf).resolve_right fun ⟨a,ra,fa⟩ => q _ ra fa
  have alone (x : X) (ox : Q o x) : x=o := by
    have stop := rb_still_next sym fixed ox
    have rx : Radial Q e x := by
      right
      rintro ⟨k,ek,xk⟩
      exact move (rb_still_next sym (rb_still_next sym stop xk) (sym _ _ ek))
    rcases axis x rx with eq|⟨_,_,p,ex⟩
    · exact eq
    have row := stop _ _ (rb_shift_back p) e ex
    obtain rfl := rx.resolve_right fun miss =>
      miss ⟨b,sym _ _ be,(row b).mpr (sym _ _ be)⟩
    exact (move stop).elim
  intro t ot
  have oo : Q o o := alone t ot ▸ ot
  apply nf
  intro u fu
  have uf := sym _ _ fu
  apply q u _ fu
  right
  rintro ⟨k,ek,uk⟩
  have ko : Radial Q k o := by
    right
    rintro ⟨z,kz,oz⟩
    obtain rfl := alone z oz
    exact move (rb_still_next sym (rb_still_next sym fixed (sym _ _ kz)) (sym _ _ ek))
  obtain ⟨x,xu⟩ := m.onto u
  have same := (m.compare (fun z => z e (sym _ _ ek)) oe xu).mpr (rb_shift_meet sym ek uk)
  obtain rfl := alone x (sym _ _ ((same o ko).mp oo))
  exact q e (.inl rfl) (sym _ _ ((dc_parallel_row sym m oe xu (fun _ => Iff.rfl) f).mpr uf))

#print axioms ex_moving
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
