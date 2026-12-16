import BinaryReturnExpand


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

theorem br_project (p : Spine Q e f o) (anc : Anchor Q e) (x y u v : X) :
    br_projection Q e f o x y u v ↔ RowProjection Q e f o x y u v := by
  have val (a b c : X) := (shift_entry p a b c).trans (row_factor p anc a b c).symm
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (val _ _ _) (and_congr (val _ _ _) Iff.rfl)

theorem br_clock (p : Spine Q e f o) (anc : Anchor Q e) (t : X) :
    br_stop Q e f o t ↔ ReturnTo Q (ProbeSymmetry Q) e f o t := by
  have tr (x y u z : X) : br_trip Q e f o x y u z ↔ BackProjection Q e f o x y u z :=
    exists_congr fun _ => and_congr (br_project p anc _ _ _ _) (br_project p anc _ _ _ _)
  constructor
  · rintro ⟨u,F,x,k,fin,row⟩
    refine ⟨u,⟨F,x,?_,fun D hd a b ab => (fin D hd a b ab).1⟩,row⟩
    exact fun P init step => k P init fun H a b y v i w m l =>
      step H a b y v i w m ((tr _ _ _ _).mp l)
  rintro ⟨u,⟨F,x,k,fin⟩,row⟩
  refine ⟨u,F,x,?_,fun D hd a b ab => ⟨fin D hd a b ab,p.thin (fin D hd a b ab)⟩,row⟩
  exact fun P init step => k P init fun H a b y v i w m l =>
    step H a b y v i w m ((tr _ _ _ _).mpr l)

/-- The binary stopping rule and the stopping rule for the
    actual labels agree without assuming equality of the two groups. -/
theorem br_label_stop {B : X → Prop} (a : Expansion Q K e f o B) (t : X) :
    br_stop Q e f o t ↔ TableReturnTo Q K e f o t :=
  (br_clock a.spine a.contact t).trans ((return_to_iff a.spine a.contact).trans (a.table t).symm)

theorem br_answers {B : X → Prop} (a : Expansion L K e f o B)
    (one : rl_once L e o) (x y z : X) :
    br_table L e f o x y z ↔ Observe L K e f o x y z := by
  apply (br_expand a.spine one x y z).trans
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr (br_label_stop a _) Iff.rfl)

theorem br_read_of (r : ReturnsAt K e f o) :
    Agree K (br_table L e f o) :=
  fun x y z => (r.observed.2.2.2 x y z).trans (br_answers r.expand (rl_once_of r) x y z).symm

theorem br_closed (w : Trial K e f o) (site : WeakSite L e f o) (p : Spine L e f o)
    (one : rl_once L e o) (g : Agree K (br_table L e f o)) : ReturnsAt K e f o := by
  have a : Expansion L K e f o (br_stop L e f o) :=
    expand_at site (fun _ _ => Or.inl) w.populated fun x y z =>
      (g x y z).trans (br_expand p one x y z)
  have h : Observed L K e f o := expand_at site (fun _ _ => Or.inl) w.populated
    fun x y z => (g x y z).trans (br_answers a one x y z)
  exact datum_returns_at (h.datum (h.recognized_iff.mpr (rl_once_commute p one)))

#print axioms br_project
#print axioms br_clock
#print axioms br_label_stop
#print axioms br_answers
#print axioms br_read_of
#print axioms br_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
