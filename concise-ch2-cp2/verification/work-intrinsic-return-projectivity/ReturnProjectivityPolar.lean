import ReturnProjectivityBase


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

/-- Negating both rows preserves comparison on a live pencil.
    The polarity change therefore preserves that comparison too. -/
theorem pj_polar_same (du : Partners K L e f o) (nk : ¬ Origin (Links K) k) (x y : X) :
    Same (Links K) k x y ↔ Same (Links L) k x y := by
  have p := (datum_returns_at du.1).spine
  obtain ⟨a,xa⟩ := (negate_bridge p).left x
  obtain ⟨b,yb⟩ := (negate_bridge p).left y
  apply ((negate_parallel p).compare nk xa yb).trans
  constructor
  · intro h w rw
    exact (sh_edge du xa w).trans ((h w ((dr_polar du k w).2.1.mpr rw)).trans
      (sh_edge du yb w).symm)
  intro h w rw
  exact (sh_edge du xa w).symm.trans ((h w ((dr_polar du k w).2.1.mp rw)).trans
    (sh_edge du yb w))

/-- The very same relations serve as dilations for both incidences. -/
theorem pj_polar_dilation (du : Partners K L e f o) :
    Dilation (Links K) D ↔ Dilation (Links L) D := by
  constructor
  · intro d
    refine ⟨d.total,fun xy => (dr_polar du _ _).2.1.mp (d.ray xy),?_⟩
    intro k x y a b nk s xa yb
    have live := (not_congr (dr_polar du k k).1).mpr nk
    exact (pj_polar_same du live a b).mp (d.compatible live
      ((pj_polar_same du live x y).mpr s) xa yb)
  intro d
  refine ⟨d.total,fun xy => (dr_polar du _ _).2.1.mpr (d.ray xy),?_⟩
  intro k x y a b nk s xa yb
  exact (pj_polar_same du nk a b).mpr (d.compatible ((not_congr (dr_polar du k k).1).mp nk)
    ((pj_polar_same du nk x y).mp s) xa yb)

/-- Probe equality survives reversal of the two first slots by
    additivity at the origin. These are exactly the rows seen by
    probes of the opposite incidence. -/
theorem pj_polar_probes (du : Partners K L e f o) (x y u v : X) :
    SameProbes (Links K) x y u v ↔ SameProbes (Links L) x y u v := by
  have p := (datum_returns_at du.1).spine
  obtain ⟨a,xa⟩ := (negate_bridge p).left x
  obtain ⟨b,ub⟩ := (negate_bridge p).left u
  have silent : SameProbes (Links K) o y o v := fun _ _ =>
    ⟨fun ⟨_,_,h⟩ => (p.origin _ h).elim,fun ⟨_,_,h⟩ => (p.origin _ h).elim⟩
  apply ((ro_sign_add p xa ub).1 silent).trans
  have hit {j k : X} (neg : IntrinsicSum (Links K) j k o) (D : X → X → Prop) (w : X) :
      ProbeHit (Links L) D j w ↔ ProbeHit (Links K) D k w :=
    exists_congr fun z => and_congr Iff.rfl (sh_edge du neg z)
  constructor
  · intro h D d
    exact (hit xa D y).trans ((h D ((pj_polar_dilation du).mpr d)).trans (hit ub D v).symm)
  intro h D d
  exact (hit xa D y).symm.trans ((h D ((pj_polar_dilation du).mp d)).trans (hit ub D v))

theorem pj_polar (du : Partners K L e f o) : pj_pair (Links K) M N ↔ pj_pair (Links L) M N :=
  ⟨fun h => ⟨h.1,h.2.1,fun mx ny => (pj_polar_probes du _ _ _ _).mp (h.2.2 mx ny)⟩,
   fun h => ⟨h.1,h.2.1,fun mx ny => (pj_polar_probes du _ _ _ _).mpr (h.2.2 mx ny)⟩⟩

theorem pj_polar_aligned (du : Partners K L e f o) (x y : X) :
    Aligned (Links K) x y ↔ Aligned (Links L) x y :=
  exists_congr fun z => and_congr (dr_polar du x z).2.1 (dr_polar du z y).2.2

theorem pj_polar_fixes (du : Partners K L e f o) (M : X → X → Prop) (x : X) :
    pj_fixes (Links K) M x ↔ pj_fixes (Links L) M x :=
  exists_congr fun y => and_congr Iff.rfl (pj_polar_aligned du x y)

theorem pj_polar_tests (du : Partners K L e f o) :
    (pj_three (Links K) ↔ pj_three (Links L)) ∧ (pj_one (Links K) ↔ pj_one (Links L)) := by
  constructor
  · refine forall_congr' fun M => forall_congr' fun N => imp_congr (pj_polar du)
      (forall_congr' fun x => forall_congr' fun y => forall_congr' fun z => ?_)
    apply imp_congr (not_congr (dr_polar du x x).1)
    apply imp_congr (not_congr (dr_polar du y y).1)
    apply imp_congr (not_congr (dr_polar du z z).1)
    apply imp_congr (not_congr (pj_polar_aligned du x y))
    apply imp_congr (not_congr (pj_polar_aligned du x z))
    apply imp_congr (not_congr (pj_polar_aligned du y z))
    apply imp_congr (pj_polar_fixes du M x)
    apply imp_congr (pj_polar_fixes du M y)
    apply imp_congr (pj_polar_fixes du M z)
    exact forall_congr' (pj_polar_fixes du M)
  exact forall_congr' fun _ => forall_congr' fun _ => imp_congr (pj_polar du) (dr_polar_dir du)

#print axioms pj_polar_same
#print axioms pj_polar_dilation
#print axioms pj_polar_probes
#print axioms pj_polar
#print axioms pj_polar_aligned
#print axioms pj_polar_fixes
#print axioms pj_polar_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
