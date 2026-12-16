import ReturnForcedMotionShift
import ReturnForcedMotionProject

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

/-- With coincident marks even one nontrivial radial walk is impossible.
    It would give a quiet point while all axial representatives would
    have contact. -/
theorem fj_single_axis (sym : ∀ x y, Q x y → Q y x) (loc : ge_axis Q e e)
    (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a) (ra : Radial Q e a) : a=e := by
  rcases loc a ra with eq|⟨_,_,_,p,cross,walk,last,_⟩
  · exact eq
  obtain ⟨x,_,_,_,_,ex,_⟩ := cross Eq Eq (sc_refl Q)
  have ne : ¬ Origin Q e := fun z => z x ex
  obtain ⟨t,rt,xt⟩ := proj x
  have et := sym _ _ ((xt e (.inl rfl)).mp (sym _ _ ex))
  obtain ⟨_,v⟩ := ge_follow p walk e
  obtain ⟨_,r,ea,_⟩ := rb_trace v
  have na : ¬ Origin Q a := fun z => ne ((sc_origin (sc_pair_run r p) ea).mpr z)
  have quiet := sc_layer r (fun U => ∀ u, ¬ Origin Q u → U u → ∃ f, sx_quiet Q e f)
    (fun u _ q => ⟨u,q⟩) (fun _ prev _ _ ⟨_,ny,hy,_⟩ => prev _ ny hy) a na last
  obtain ⟨f,q⟩ := quiet
  obtain ⟨b,rb,fb⟩ := proj f
  rcases ge_target ne loc rb with eq|⟨⟨_,_,d,eb⟩,_⟩
  · subst b
    exact (q t rt ((fb t rt).mpr et)).elim
  obtain ⟨u,ru,bu⟩ := (rb_contact_move (e:=e) sym d eb).mp ⟨t,rt,et⟩
  exact (q u ru ((fb u ru).mpr bu)).elim

/-- If the two marks coincide, the projection at the reference agrees
    on all inputs. Turns transfer this agreement to every column. -/
theorem fj_single_row (sym : ∀ x y, Q x y → Q y x) (loc : ge_axis Q e e)
    (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (x y : X) : SameRow Q x y := by
  have flat (v : X) : Q v e ↔ Q e e := by
    obtain ⟨a,ra,va⟩ := proj v
    have ae := fj_single_axis sym loc proj ra
    subst a
    exact va e (.inl rfl)
  intro t
  obtain ⟨b,D,d,tb,a,ra,ab⟩ := turn t
  have ae := fj_single_axis sym loc proj ra
  subst a
  obtain ⟨u,xu⟩ := d.left x
  obtain ⟨v,yv⟩ := d.left y
  have col (z : X) : Q z b ↔ Q z e :=
    ⟨fun h => sym _ _ ((ab z).mpr (sym _ _ h)),fun h => sym _ _ ((ab z).mp (sym _ _ h))⟩
  exact ((d.edge xu tb).trans ((col u).trans (flat u))).trans
    ((d.edge yv tb).trans ((col v).trans (flat v))).symm

/-- A single displaced row excludes coincident marks and supplies the
    calibrated motion, without naming any neighbour or quiet direction. -/
theorem fj_free_shift (sym : ∀ x y, Q x y → Q y x)
    (move : ∃ P x, Generation.Parallel Q P ∧ P o x ∧ ¬ SameRow Q o x)
    (loc : ge_axis Q e o) (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) :
    e≠o ∧ ∃ M, ex_shift Q e o M := by
  have neq : e≠o := by
    intro eq
    subst o
    obtain ⟨_,x,_,_,moved⟩ := move
    exact moved (fj_single_row sym loc proj turn e x)
  exact ⟨neq,fj_shift sym move loc proj turn neq⟩

#print axioms fj_single_axis
#print axioms fj_single_row
#print axioms fj_free_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
