import SymmetryCoreProducts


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

local notation "L" => Links K

theorem sc_at (ho : Origin L o) (ax : AxisOrbit K e o)
    (nx : ¬ Origin L x) (a : Aligned L e x) : Partner K e x :=
  (ax.1 x a).resolve_left fun h => nx (h.symm ▸ ho)

theorem sc_orbit (ho : Origin L o) (ax : AxisOrbit K e o) (rot : Orient K e)
    (nx : ¬ Origin L x) (ny : ¬ Origin L y) (a : Aligned L x y) : Partner K x y := by
  obtain ⟨b,⟨D,d,xb⟩,eb⟩ := rot x
  obtain ⟨c,yc⟩ := d.1 y
  have g := Transport.links d
  have pb := sc_at ho ax (fun z => nx ((g.origin xb).mpr z)) eb
  have bc := four_aligned g xb yc a
  have ec : Aligned L e c := by
    obtain ⟨_,_,m,v⟩ := id pb
    exact total_on_axis m v bc
  exact total_orbit_transfer d xb yc pb (sc_at ho ax (fun z => ny ((g.origin yc).mpr z)) ec)

/-- The silence test is symmetric before the chart or the
    normalized displacement has been constructed. -/
theorem sc_reverse (ho : Origin L o) (ax : AxisOrbit K e o) (rot : Orient K e)
    (ny : ¬ Origin L y) (h : sx_quiet L x y) : sx_quiet L y x := by
  intro t rt xt
  have nt : ¬ Origin L t := fun z => z _ (links_swap xt)
  obtain ⟨M,N,m,yt⟩ := sc_orbit ho ax rot ny nt ⟨t,rt,fun _ => Iff.rfl⟩
  obtain ⟨b,bx⟩ := m.2.1.2.1 x
  obtain ⟨a,ra,row⟩ := total_aligned_flip (m.2.1.aligned bx)
  exact h a ra (links_swap ((row y).mpr ((m.swap.link bx yt).mpr xt)))

theorem sc_transfer (s : Equivalent Q (Links K)) : sx_quiet Q x y ↔ sx_quiet (Links K) x y :=
  ⟨fun h t r k => h t ((s.radial _ _).mpr r) ((s _ _).mpr k),
    fun h t r k => h t ((s.radial _ _).mp r) ((s _ _).mp k)⟩

theorem sc_position (s : Equivalent Q (Links K))
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) : RawOrient K e := by
  intro x
  obtain ⟨y,D,d,xy,ay⟩ := turn x
  exact ⟨y,D,sc_coupled s d,xy,(aligned_change s _ _).mp ay⟩

theorem sc_orient (s : Equivalent Q (Links (sx_edges Q e o)))
    (rot : RawOrient (sx_edges Q e o) e) : Orient (sx_edges Q e o) e := by
  intro x
  obtain ⟨a,D,d,xa,ea⟩ := rot x
  exact ⟨a,⟨D,sx_keep s d,xa⟩,ea⟩

#print axioms sc_at
#print axioms sc_orbit
#print axioms sc_reverse
#print axioms sc_transfer
#print axioms sc_position
#print axioms sc_orient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
