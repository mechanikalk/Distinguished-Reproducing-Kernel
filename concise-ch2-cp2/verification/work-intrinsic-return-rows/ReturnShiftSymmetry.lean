import ReturnShiftDual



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


variable {L A B : X → X → X → Prop}


/-- The operation commutes with every complete correspondence of
    tables. No admissibility or marking is used in this direction. -/
theorem sh_transport (c : Corresponds D K L) :
    Corresponds D (sh_table K) (sh_table L) := by
  have d : Bridge (Links K) (Links L) D :=
    ⟨c.1.1,c.1.2,fun h k => or_congr (c.edges.edge h k) (c.edges.edge k h)⟩
  have keep {x y a u v b} (dx : D x u) (dy : D y v) (da : D a b) :
      sh_keep (Links K) x y a ↔ sh_keep (Links L) u v b := by
    constructor
    · intro h i j hi shift
      obtain ⟨l,li⟩ := d.right i
      obtain ⟨m,mj⟩ := d.right j
      exact (d.edge da mj).mp (h l m ((d.edge dx li).mpr hi) (push_sum d.flip dy li mj shift))
    intro h i j hi shift
    obtain ⟨l,il⟩ := d.left i
    obtain ⟨m,jm⟩ := d.left j
    exact (d.edge da jm).mpr (h l m ((d.edge dx il).mp hi) (push_sum d dy il jm shift))
  have iff_only {p q p' q' : Prop} (a : p ↔ p') (b : q ↔ q') :
      (p ↔ q) ↔ (p' ↔ q') :=
    ⟨fun g => a.symm.trans (g.trans b),fun g => a.trans (g.trans b.symm)⟩
  refine ⟨c.1,?_⟩
  intro x y z u v t dx dy dz
  refine and_congr (c.1.exists_iff fun da => c.1.exists_iff fun db => c.2 da db dz)
    (c.1.all_iff fun dw => iff_only (d.edge dz dw) ?_)
  exact and_congr
    (c.1.exists_iff fun da => c.1.exists_iff fun di =>
      and_congr (keep dx dy da) (and_congr (c.2 da dy di) (d.edge di dw)))
    (c.1.exists_iff fun db => c.1.exists_iff fun dj =>
      and_congr (keep dy dx db) (and_congr (c.2 dx db dj) (d.edge dj dw)))

theorem sh_congr (g : Agree K L) : Agree (sh_table K) (sh_table L) := by
  have c : Corresponds Eq K L :=
    ⟨(corresponds_identity K).1,by rintro _ _ _ _ _ _ rfl rfl rfl; exact g _ _ _⟩
  exact fun _ _ _ => (sh_transport c).2 rfl rfl rfl

theorem sh_across (du : Partners K L e f o) (dv : Partners A B i j k) :
    Corresponds D K A ↔ Corresponds D L B := by
  have l := (sh_choose (datum_returns_at du.1)).mp du
  have b := (sh_choose (datum_returns_at dv.1)).mp dv
  exact ⟨fun c => ⟨c.1,fun dx dy dz =>
      (l _ _ _).trans (((sh_transport c).2 dx dy dz).trans (b _ _ _).symm)⟩,
    fun c => ⟨c.1,fun dx dy dz => (sh_reverse du _ _ _).symm.trans
      (((sh_transport c).2 dx dy dz).trans (sh_reverse dv _ _ _))⟩⟩

theorem sh_symmetry (du : Partners K L e f o) :
    Corresponds D K K ↔ Corresponds D L L := sh_across du du

#print axioms sh_transport
#print axioms sh_congr
#print axioms sh_across
#print axioms sh_symmetry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
