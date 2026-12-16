import BinaryReturnTable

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

variable {R : X → X → Prop}

/-- These transports compare propositions pointwise.
    No identity between the relation-valued functions is required. -/
theorem bn_move_symmetry (s : Equivalent Q R) (m : ProbeSymmetry Q D) :
    ProbeSymmetry R D :=
  ⟨m.1,m.2.1,fun a b => probes_under s (m.2.2 a b)⟩

theorem bn_move_change (s : Equivalent Q R) : br_change Q ↔ br_change R :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr ⟨bn_move_symmetry s,bn_move_symmetry s.reverse⟩
      (and_congr Iff.rfl (and_congr (s _ _) (not_congr (s _ _))))

theorem bn_move_pair (s : Equivalent Q R) (m : rl_pair Q M N) : rl_pair R M N :=
  ⟨power_line_along s m.1,power_line_along s m.2.1,
    fun a b => ⟨probes_under s (m.2.2 a b).1,probes_under s (m.2.2 a b).2⟩⟩

theorem bn_move_seen (s : Equivalent Q R) (h : rl_seen Q x y u v) :
    rl_seen R x y u v := by
  intro M N m
  have hit (a b : X) : ProbeHit Q M a b ↔ ProbeHit R M a b :=
    exists_congr fun _ => and_congr Iff.rfl (s _ _)
  exact (hit x y).symm.trans ((h _ _ (bn_move_pair s.reverse m)).trans (hit u v))

theorem bn_move_round (s : Equivalent Q R) (e o : X) : rl_round Q e o ↔ rl_round R e o := by
  refine forall_congr' fun a => imp_congr (s.radial e a) (or_congr Iff.rfl ?_)
  refine exists_congr fun z => forall_congr' fun b => ?_
  have h : (∃ M N, rl_pair Q M N ∧ M e z ∧ M z b) ↔
      ∃ M N, rl_pair R M N ∧ M e z ∧ M z b :=
    exists_congr fun _ => exists_congr fun _ =>
      and_congr ⟨bn_move_pair s,bn_move_pair s.reverse⟩ Iff.rfl
  exact ⟨fun v => h.symm.trans v,fun v => h.trans v⟩

theorem bn_move_once (s : Equivalent Q R) (e o : X) : rl_once Q e o ↔ rl_once R e o := by
  refine forall_congr' fun a => imp_congr (s.radial e a) (or_congr Iff.rfl ?_)
  refine exists_congr fun M => exists_congr fun N =>
    and_congr ⟨bn_move_pair s,bn_move_pair s.reverse⟩ (forall_congr' fun b => ?_)
  have h : (∃ t, M e t ∧ SameRow Q t b) ↔ ∃ t, M e t ∧ SameRow R t b :=
    exists_congr fun _ => and_congr Iff.rfl (s.row _ _)
  exact ⟨fun v => h.symm.trans v,fun v => h.trans v⟩

theorem bn_patch_to (s : Equivalent Q R) (test : rl_patch Q e f) : rl_patch R e f := by
  have near (y : X) : R e y ∨ y=f → Q e y ∨ y=f :=
    fun h => h.imp (s _ _).mpr id
  intro x ex
  obtain ⟨a,b,g⟩ := test x ((s e x).mpr ex)
  refine ⟨a,b,?_⟩
  intro y hy
  obtain ⟨⟨p,l,r,back⟩,pairs⟩ := g y (near y hy)
  refine ⟨⟨p,probes_under s l,probes_under s r,?_⟩,?_⟩
  · intro w ew u v
    exact (s.row w y).mp (back w ((s e w).mpr ew)
      (bn_move_seen s.reverse u) (bn_move_seen s.reverse v))
  intro z hz
  obtain ⟨u,v,l₁,r₁,l₂,r₂,c,k⟩ := pairs z (near z hz)
  exact ⟨u,v,probes_under s l₁,probes_under s r₁,probes_under s l₂,probes_under s r₂,
    probes_under s c,fun eq => (aligned_change s _ _).mp (k eq)⟩

theorem bn_move_patch (s : Equivalent Q R) (e f : X) :
    rl_patch Q e f ↔ rl_patch R e f :=
  ⟨bn_patch_to s,bn_patch_to s.reverse⟩

theorem bn_move_rule (s : Equivalent Q R) (e f o : X) :
    rl_rule Q e f o ↔ rl_rule R e f o :=
  and_congr (bn_move_round s e o) (bn_move_patch s e f)

#print axioms bn_move_symmetry
#print axioms bn_move_change
#print axioms bn_move_pair
#print axioms bn_move_seen
#print axioms bn_move_round
#print axioms bn_move_once
#print axioms bn_patch_to
#print axioms bn_move_patch
#print axioms bn_move_rule
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

