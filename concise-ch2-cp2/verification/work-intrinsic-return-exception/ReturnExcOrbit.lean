import ReturnTransOpposite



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


/-- Full radial coverage extends to every name of a covered row. -/
theorem ex_cover_axis (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (al : Aligned Q e x) : ∃ P R, sc_pair Q P R ∧ P e x := by
  obtain ⟨a,r,row⟩ := al
  obtain ⟨_,_,m,ea⟩ := axes _ r
  obtain ⟨_,p,h⟩ := ge_saturate m
  exact ⟨_,_,p,h _ _ _ ea row⟩

/-- Moving both entries into a common frame transports radial coverage
    to every aligned pair. No isolated point is needed. -/
theorem ex_orbit (_sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (al : Aligned Q x y) : ∃ P R, sc_pair Q P R ∧ P x y := by
  obtain ⟨a,_,d,xa,ea⟩ := turn x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨_,_,m,u⟩ := ex_cover_axis axes ea
  have ab := four_aligned d xa yb al
  have eb := total_aligned_flip ((m.1.2.2 u b).mpr (total_aligned_flip ab))
  obtain ⟨_,_,n,v⟩ := ex_cover_axis axes eb
  exact ⟨_,_,ir_pair d.flip (sc_join (rb_shift_back m) n),a,b,xa,yb,e,u,v⟩

theorem ex_reverse (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (h : sx_quiet Q x y) : sx_quiet Q y x := by
  intro t rt xt
  obtain ⟨_,_,m,yt⟩ := ex_orbit sym axes turn
    (show Aligned Q y t from ⟨t,rt,fun _ => Iff.rfl⟩)
  obtain ⟨b,bx⟩ := m.2.1.2.1 x
  obtain ⟨a,ra,row⟩ := total_aligned_flip (m.2.1.aligned bx)
  exact h a ra (sym _ _ ((row y).mpr (((sc_swap sym m).2.2 bx yt).mpr xt)))

theorem ex_live (ne : ¬ Origin Q e)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) (x : X) :
    ¬ Origin Q x := by
  obtain ⟨_,_,d,xa,ea⟩ := turn x
  obtain ⟨_,_,m,u⟩ := ex_cover_axis axes ea
  exact fun z => ne ((sc_origin m u).mpr ((d.origin xa).mp z))

theorem ex_self (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (self : sx_quiet Q e e) (x : X) : sx_quiet Q x x := by
  obtain ⟨a,_,d,xa,ea⟩ := turn x
  obtain ⟨_,_,m,u⟩ := ex_cover_axis axes ea
  have off : sx_quiet Q e a := by
    intro t rt at'
    obtain ⟨b,rb,eb⟩ := (rb_contact_move (e:=e) sym m u).mpr ⟨t,rt,at'⟩
    exact self b rb eb
  have same : sx_quiet Q a a := by
    intro t rt at'
    have al : Aligned Q a t := ⟨t,rt,fun _ => Iff.rfl⟩
    obtain ⟨b,rb,row⟩ := total_aligned_flip ((m.1.2.2 u t).mpr (total_aligned_flip al))
    exact off b rb (sym _ _ ((row a).mpr (sym _ _ at')))
  exact rr_quiet d.flip xa xa same

#print axioms ex_cover_axis
#print axioms ex_orbit
#print axioms ex_reverse
#print axioms ex_live
#print axioms ex_self
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
