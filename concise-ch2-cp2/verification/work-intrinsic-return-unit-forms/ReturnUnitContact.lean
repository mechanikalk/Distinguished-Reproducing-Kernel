import ReturnUnitCommutation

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

variable {A B : X → X → X → X → Prop} {r q : X}

/-- Only the forward direction of the given comparison is tested. -/
def mg_central_contacts (Q M : X → X → Prop) :=
  ∀ {x y u v}, M x u → M y v → Q x y → Q u v

/-- Totality and the square law already imply surjectivity on rows. -/
theorem mg_central_onto (all : ∀ x, ∃ y, M x y) (i : mg_central_involutive Q M)
    (x : X) : ∃ y, SaturateRows Q M y x := by
  obtain ⟨y,m⟩ := all x
  obtain ⟨z,n⟩ := all y
  exact ⟨y,z,n,i m n⟩

/-- Applying forward preservation twice reflects every contact. -/
theorem mg_central_bridge (p : Spine Q e f o) (all : ∀ x, ∃ y, M x y)
    (i : mg_central_involutive Q M) (h : mg_central_contacts Q M) :
    Bridge Q Q (SaturateRows Q M) := by
  have rows {x y u v} (r : SameRow Q x u) (t : SameRow Q y v) : Q x y ↔ Q u v :=
    (r y).trans ⟨fun hit => p.symmetric ((t u).mp (p.symmetric hit)),
      fun hit => p.symmetric ((t u).mpr (p.symmetric hit))⟩
  refine ⟨?_,mg_central_onto all i,?_⟩
  · intro x
    obtain ⟨y,m⟩ := all x
    exact ⟨y,y,m,fun _ => Iff.rfl⟩
  rintro x y u v ⟨b,m,r⟩ ⟨c,n,t⟩
  apply Iff.trans _ (rows r t)
  refine ⟨h m n,?_⟩
  obtain ⟨_,k⟩ := all b
  obtain ⟨_,l⟩ := all c
  exact fun hit => (rows (i m k) (i n l)).mp (h k l hit)

/-- A central map sends every live label along its own line.
    Nothing about images of the blank row is needed for this step. -/
theorem mg_central_aligned (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (c : mg_central Q e M) (n : ¬ Origin Q x) (m : M x y) : Aligned Q x y := by
  have p := s.1.spine
  obtain ⟨D,t,d,xt,rt⟩ := mg_central_move s x
  have g := ix_pair_bridge s d
  obtain ⟨u,yu⟩ := d.1 y
  obtain ⟨b,tb⟩ := all t
  have row := c D d m xt yu tb
  have nt : ¬ Origin Q t := fun z => n ((g.origin xt).mpr z)
  have rb := mg_central_axis p c rt tb
  exact four_aligned g.flip xt yu ⟨b,(p.pencil rt nt b).mpr rb,fun k => (row k).symm⟩

/-- Each pencil is tracked by the incidence isometry and is unchanged
    by centrality. This yields homogeneity, without imposing linearity. -/
theorem mg_central_parallel (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (c : mg_central Q e M) (d : Bridge Q Q (SaturateRows Q M)) :
    Generation.Parallel Q (SaturateRows Q M) := by
  have p := s.1.spine
  refine ⟨d.left,d.right,?_⟩
  intro k x y u v nk xu yv
  obtain ⟨l,m⟩ := all k
  have kl : SaturateRows Q M k l := ⟨l,m,fun _ => Iff.rfl⟩
  have nl : ¬ Origin Q l := fun z => nk ((d.origin kl).mpr z)
  exact (bridge_pencil d kl xu yv).trans
    (p.aligned_probe nk nl (mg_central_aligned s all c nk m) u v).symm

theorem mg_central_line_of_bridge (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (c : mg_central Q e M) (d : Bridge Q Q (SaturateRows Q M)) :
    mg_central_line Q e M := by
  have p := s.1.spine
  have par := mg_central_parallel s all c d
  intro a x y ea rx m
  exact ev_scaled_axis p (cx_ab s (p.parallel_product par (p.bridge_pin d)
    ⟨a,ea,fun _ => Iff.rfl⟩ rx ⟨y,m,fun _ => Iff.rfl⟩))

theorem mg_central_contacts_pull (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (c : mg_central Q e M) (i : mg_central_involutive Q M) (h : mg_central_contacts Q M) :
    ev_pull Q M :=
  (mg_central_homogeneous s all c).mp
    (mg_central_line_of_bridge s all c (mg_central_bridge s.1.spine all i h))

#print axioms mg_central_contacts
#print axioms mg_central_onto
#print axioms mg_central_bridge
#print axioms mg_central_aligned
#print axioms mg_central_parallel
#print axioms mg_central_line_of_bridge
#print axioms mg_central_contacts_pull
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
