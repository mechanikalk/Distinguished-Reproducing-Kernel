import BinaryReturnStop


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

theorem br_slide (pi : Partner K f i) : Slide L f M ↔ Slide L i M :=
  ⟨fun m => ⟨m.toParallel,fun h => (cm_partner_same pi _ _).mpr (m.along h)⟩,
   fun m => ⟨m.toParallel,fun h => (cm_partner_same pi _ _).mp (m.along h)⟩⟩

theorem br_pulse (pi : Partner K f i) (t : X) :
    br_stop L e f o t ↔ br_stop L e i o t := by
  have val (a b c : X) : ShiftEntry L e f o a b c ↔ ShiftEntry L e i o a b c :=
    exists_congr fun _ => exists_congr fun _ =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr (br_slide pi) Iff.rfl))
  have pr (x y u v : X) : br_projection L e f o x y u v ↔ br_projection L e i o x y u v :=
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr (val _ _ _) (and_congr (val _ _ _) Iff.rfl)
  have tr (x y u v : X) : br_trip L e f o x y u v ↔ br_trip L e i o x y u v :=
    exists_congr fun _ => and_congr (pr _ _ _ _) (pr _ _ _ _)
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr ?_ Iff.rfl
  exact ⟨fun k P start step => k P start fun H a b y v j w m l =>
    step H a b y v j w m ((tr _ _ _ _).mp l),
    fun k P start step => k P start fun H a b y v j w m l =>
    step H a b y v j w m ((tr _ _ _ _).mpr l)⟩

theorem br_path (p : Spine L e i o) (w : Trial K e i o) (f b h z t : X) :
    JointTrack K e f o b h z t ↔ PencilTrack L e f o b h z t := by
  have panel (a b c d : X) : JointPanel K e f o a b c d ↔ PencilPanel L e f o a b c d :=
    exists_congr fun x => exists_congr fun y => exists_congr fun u => exists_congr fun v =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (joint_path p w x y u v))))
  exact ⟨fun k P st step => k P st fun x y u v j l m =>
    step x y u v j ((panel _ _ _ _).mp l) ((panel _ _ _ _).mp m),
    fun k P st step => k P st fun x y u v j l m =>
    step x y u v j ((panel _ _ _ _).mpr l) ((panel _ _ _ _).mpr m)⟩

theorem br_reframe (p : Spine L e i o) (w : Trial K e i o) (pi : Partner K f i) :
    Agree (br_table L e f o) (br_table L e i o) := by
  have pf := pair_back pi
  have nf := pf.live p.upright
  obtain ⟨a,d,gf⟩ := p.cover f
  have ao := p.silent gf.1 (link ((p.vertical f).mpr pf.aligned) (flip gf.2.2.1))
  subst a
  have nd : ¬ Origin L d := by
    intro hd
    have eq := p.pin hd
    subst d
    exact nf ((p.incidence.strip _ _ _ p.origin gf).symm ▸ p.origin)
  have val (a b c : X) : br_entry L e f o a b c ↔ br_entry L e i o a b c :=
    exists_congr fun _ => exists_congr fun _ =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr (br_slide pi) Iff.rfl))
  intro x y z
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (val _ _ _) (and_congr (br_pulse pi _)
      (and_congr (val _ _ _) ((br_path p w f _ _ _ _).symm.trans
        ((cm_track p w gf nf nd _ _ _ _).trans (joint_track p w _ _ _ _)))))

theorem br_ordinary (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (move : br_change L) (one : rl_once L e o) (test : rl_patch L e f) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o := by
  obtain ⟨i,pi,w,site,p⟩ := br_frame g part move one test
  exact ⟨i,pi,br_closed w site p one fun x y z => (g x y z).trans (br_reframe p w pi x y z)⟩

#print axioms br_slide
#print axioms br_pulse
#print axioms br_path
#print axioms br_reframe
#print axioms br_ordinary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
