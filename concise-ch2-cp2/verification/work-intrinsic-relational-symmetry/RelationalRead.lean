import ObservedEntry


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

/-- A paired change of a binary relation. It reads no table labels. -/
def rl_pair (Q M N : X → X → Prop) :=
  LineMotion Q M ∧ LineMotion Q N ∧
  ∀ {x y u v}, M x u → N y v → SameProbes Q x y u v ∧ SameProbes Q y x v u

theorem rl_old (r : ReturnsAt K e f o) (m : LinkedPair K M N) : rl_pair L M N :=
  ⟨m.1,m.2.1,fun a b => ⟨r.source.paired_probes m a b,r.source.paired_probes m.swap b a⟩⟩

theorem rl_probes (same : SameProbes L x y u v) (m : LinkedPair K M N) :
    ProbeHit L M x y ↔ ProbeHit L M u v :=
  m.probe_dilate.trans ((same _ m.dilate).trans m.probe_dilate.symm)

theorem rl_read (s : SameProbes L x y u v) :
    SymmetryPairing K e x y a ↔ SymmetryPairing K e u v a := by
  have move {M N : X → X → Prop} {b d : X} (m : LinkedPair K M N) (yb : M y b) (vd : M v d) :
      Links K x b ↔ Links K u d :=
    (m.probe_row yb (z:=y) (fun _ => Iff.rfl)).symm.trans
      ((rl_probes s m).trans (m.probe_row vd (z:=v) (fun _ => Iff.rfl)))
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro h M N t d m et vd
    obtain ⟨_,yb⟩ := m.1.1 y
    exact (move m yb vd).symm.trans (h M N t _ m et yb)
  intro h M N t b m et yb
  obtain ⟨_,vd⟩ := m.1.1 v
  exact (move m yb vd).trans (h M N t _ m et vd)

/-- The direct read has no chain of substitutions. All occurrences
    have addresses, even before the constant row is available. -/
theorem rl_address (g : Agree K (JointRead K e f o)) (seen : ob_occurs K x) : Address K e x := by
  obtain ⟨u,v,h|h|h⟩ := seen
  · exact ((g _ _ _).mp h).1
  · exact ((g _ _ _).mp h).2.1
  obtain ⟨_,_,_,_,_,_,_,_,track⟩ := (g _ _ _).mp h
  exact aligned_address ⟨x,track (fun a _ => Radial L e a) (.inl rfl)
    (by rintro _ _ _ _ _ ⟨_,_,_,_,_,_,p,_⟩ _; exact p.1),fun _ => Iff.rfl⟩

theorem rl_transfer (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (s : SameProbes L x y u v) : ∀ z, K x y z ↔ K u v z := by
  intro z
  have a (i j : X) : Address K e i ↔ Address K e j :=
    ⟨fun _ => rl_address g (part j),fun _ => rl_address g (part i)⟩
  have entry (t : X) : JointEntry K e f o x y t ↔ JointEntry K e f o u v t :=
    exists_congr fun _ => exists_congr fun _ => and_congr (rl_read s) Iff.rfl
  refine (g x y z).trans (Iff.trans ?_ (g u v z).symm)
  exact and_congr (a x u) (and_congr (a y v)
    (exists_congr fun _ => exists_congr fun _ => exists_congr fun t =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr (entry t) Iff.rfl))))

theorem rl_lift (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (m : rl_pair L M N) : LinkedPair K M N :=
  ⟨m.1,m.2.1,fun a b k => ⟨rl_transfer g part (m.2.2 a b).1 k,rl_transfer g part (m.2.2 a b).2 k⟩⟩

theorem rl_rows (g : Agree K (JointRead K e f o)) : Transport K (SameRow L) :=
  ⟨fun x => ⟨x,fun _ => Iff.rfl⟩,fun x => ⟨x,fun _ => Iff.rfl⟩,
    fun r s z => (g _ _ _).trans ((joint_read_rows e f o r s z).trans (g _ _ _).symm)⟩

#print axioms rl_pair
#print axioms rl_old
#print axioms rl_probes
#print axioms rl_read
#print axioms rl_address
#print axioms rl_transfer
#print axioms rl_lift
#print axioms rl_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
