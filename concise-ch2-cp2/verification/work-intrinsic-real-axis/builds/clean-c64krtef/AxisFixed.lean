import AxisName
import AxisRecover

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

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s d : X}

namespace RealAxis
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Before requiring any missing point to exist, recover exactly the
   scalars fixed under all symmetries of the entire graph. -/
theorem fixed_iff_names (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : Copies F e o t) (x : X) :
    let P := Links (Entries F)
    SymmetryTest.Fixed (Entries F) x ↔ Named P e x ∨
      (Radial P e x ∧ ∃ y, P x y ∧ Named P e y) := by
  intro P
  have d := r.source.diagonal.tests
  have p := r.spine
  have ft := flag_tests d
  have fp := flag_spine p
  have anc := ft.1.geometry.anchor
  have cov := OrbitTest.row_cover F r (pair_rows_all r h)
  have m0 := twin_mobile ft (flag_twin d)
  obtain ⟨i,gi⟩ := cover_generator m0 cov
  have turn := (generator_iff m0).mp gi
  have basic : Basis.Basic (FlagPlane (Links (Entries F)) e f) (east p) (north p) i :=
    ⟨turn.panel,Polar.no_return fp anc,turn.turn⟩
  have m := on_turn m0 turn
  have loc := (norm_recover ft (flag_twin d) cov).2.1.1
  have lft := flag_lift p
  have sep := (unit_alone_iff d).mp ((germ_iff r).mp (pair_germ r h))
  have ax := (SymmetryTest.axis_iff F r).mp (pair_rows_all r h)
  obtain ⟨u,rfl⟩ := lft.onto x
  apply (SymmetryTest.fixed_iff F r ax _).trans
  apply (lft.adjoint p (a:=east p) (b:=north p) (x:=u) (y:=u) rfl rfl).symm.trans
  apply (fixed_names ft basic m cov loc sep u).trans
  have nm := lift_name lft p (ae:=east p) rfl
  exact or_congr (nm u) (and_congr (lft.axis_iff (a:=east p) rfl u)
    (lft.witness fun v => and_congr (Iff.rfl : FlagPlane P e f u v ↔ P u.point v.point) (nm v)))

/- Not even compatibility is needed for uniqueness once a ball list
   touches the point. Recover convergence of the original centres. -/
theorem pinned (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : Copies F e o t) (pr : Printed (Links (Entries F)) e e U)
    (rz : Radial (Links (Entries F)) e z) (tch : Touches (Links (Entries F)) e U z) :
    let P := Links (Entries F)
    SymmetryTest.Fixed (Entries F) z ∧ End P e U z ∧
      ∀ y, Radial P e y → Touches P e U y → y=z := by
  intro P
  have d := r.source.diagonal.tests
  have p := r.spine
  have ft := flag_tests d
  have fp := flag_spine p
  have anc := ft.1.geometry.anchor
  have cov := OrbitTest.row_cover F r (pair_rows_all r h)
  have m0 := twin_mobile ft (flag_twin d)
  obtain ⟨i,gi⟩ := cover_generator m0 cov
  have turn := (generator_iff m0).mp gi
  have basic : Basis.Basic (FlagPlane (Links (Entries F)) e f) (east p) (north p) i :=
    ⟨turn.panel,Polar.no_return fp anc,turn.turn⟩
  have m := on_turn m0 turn
  have loc := (norm_recover ft (flag_twin d) cov).2.1.1
  have lft := flag_lift p
  have sep := (unit_alone_iff d).mp ((germ_iff r).mp (pair_germ r h))
  have ax := (SymmetryTest.axis_iff F r).mp (pair_rows_all r h)
  let V := Pull U (Flag.point (Q:=P) (e:=e) (f:=f))
  have uv : ∀ n x, V n x ↔ U n.point x.point := fun _ _ => Iff.rfl
  have pv : Printed (FlagPlane P e f) (east p) (east p) V :=
    lift_printed lft p rfl (.inl rfl) pr
  have radial : ∀ n x, Mark P e n → U n x → Radial P e x :=
    fun _ _ _ v => printed_radial p (.inl rfl) pr v
  have axis := lft.axis_iff (a:=east p) rfl
  have lift := lift_touches_iff lft p (ae:=east p) rfl uv radial
  obtain ⟨u,rfl⟩ := lft.onto z
  have a := (axis u).mpr rz
  have b := (lift u rz).mpr tch
  obtain ⟨fixed,_,single⟩ := touch_pin basic fp anc m loc sep pv a b
  refine ⟨(SymmetryTest.fixed_iff F r ax _).mpr ((lft.adjoint p rfl rfl).mp fixed),?_,?_⟩
  · intro s ps
    obtain ⟨S,rfl⟩ := lft.onto s
    have mark := lift_mark_iff lft p (ae:=east p) rfl
    obtain ⟨n,mn,lim⟩ := touch_end basic fp anc m loc pv a b S
      ((lift_positive_iff lft p (ae:=east p) rfl S).mpr ps)
    refine ⟨n.point,(mark n).mp mn,?_⟩
    intro k mk nk x read
    obtain ⟨K,rfl⟩ := lft.onto k
    obtain ⟨X',rfl⟩ := lft.onto x
    exact (lift_ball_iff lft p (ae:=east p) rfl X' u S (radial _ _ mk read)).mp
      (lim K ((mark K).mpr mk) ((lift_later_iff lft p rfl _ _).mpr nk) X' read)
  intro y ry old
  obtain ⟨w,rfl⟩ := lft.onto y
  exact congrArg Flag.point (single w ((axis w).mpr ry) ((lift w ry).mpr old))

#print axioms fixed_iff_names
#print axioms pinned
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
