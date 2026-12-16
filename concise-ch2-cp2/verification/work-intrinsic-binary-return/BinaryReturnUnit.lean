import BinaryReturnLaw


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

theorem br_realizes (h : br_law Q e f o) (one : rl_once Q e o) :
    ∃ i, RealizesTable Q e i o (br_table Q e f o) := by
  obtain ⟨i,_,r⟩ := br_single h one
  exact ⟨i,r.datum,fun x y => (h.1 x y).trans (r.expand.edges x y)⟩

theorem br_measure (h : br_law Q e f o) (one : rl_once Q e o) :
    let A := br_table Q e f o
    Agree A (Dual Q e true) ∧ Agree (ReadQ A) (Projective.quadrance Q e true) ∧
    Agree (ReadS A) (Projective.spread Q e true) := by
  obtain ⟨_,r⟩ := br_realizes h one
  exact ⟨r.dual,r.readings⟩

theorem br_unit_iff (h : br_law Q e f o) (one : rl_once Q e o)
    (k : br_law Q a b c) (other : rl_once Q a c) :
    c=o ∧ (Agree (br_table Q e f o) (br_table Q a b c) ↔ e=a) := by
  obtain ⟨_,r⟩ := br_realizes h one
  obtain ⟨_,s⟩ := br_realizes k other
  exact ⟨r.spine.pin s.spine.origin,r.unit s⟩

theorem br_symmetry (h : br_law Q e f o) (one : rl_once Q e o) (D : X → X → Prop) :
    Transport (br_table Q e f o) D ↔ ProbeSymmetry Q D := by
  obtain ⟨_,_,r⟩ := br_single h one
  apply (r.coupled_iff D).symm.trans
  constructor
  · intro c
    apply bn_move_symmetry h.1.reverse
    exact ⟨c.1,c.2.1,fun a b => rl_all_read r (c.2.2 a b)⟩
  exact fun m => (bn_move_symmetry h.1 m).coupled

theorem br_paired (h : br_law Q e f o) (one : rl_once Q e o) (M N : X → X → Prop) :
    LinkedPair (br_table Q e f o) M N ↔ rl_pair Q M N := by
  obtain ⟨_,_,r⟩ := br_single h one
  exact ⟨fun m => bn_move_pair h.1.reverse (rl_old r m),
    fun m => rl_lift r.read (ob_all r) (bn_move_pair h.1 m)⟩

/-- Repetition is independent of the choice of first mark once
    single return has been recovered. -/
theorem br_repeat_iff (h : br_law Q e f o) (one : rl_once Q e o) :
    rl_round Q e o ↔ contact_repeat Q := by
  obtain ⟨_,_,r⟩ := br_single h one
  exact (bn_move_round h.1 _ _).trans ((rl_history r).trans (contact_incidence r h.1).symm)

theorem br_unit_orbit (h : br_law Q e f o) (rep : rl_round Q e o) (a c : X) :
    (∃ b, br_law Q a b c ∧ rl_round Q a c) ↔
      c=o ∧ DistinctAxis Q a ∧ ∃ D, Transport (br_table Q e f o) D ∧ D e a := by
  have one := br_once_of h rep
  obtain ⟨i,r⟩ := br_realizes h one
  have p := r.spine
  obtain ⟨anc,comm⟩ := (commute_presents p).mp r.presents
  constructor
  · rintro ⟨b,k,t⟩
    obtain ⟨_,s⟩ := br_realizes k (br_once_of k t)
    have na := (normal_axes s.spine s.anchor).1
    obtain ⟨D,d,ea⟩ := normal_probe p anc ((commute_abelian p).mp comm) na
    exact ⟨p.pin s.spine.origin,fun u => s.spine.axis u,D,(br_symmetry h one D).mpr d,ea⟩
  rintro ⟨eq,da,D,d,ea⟩
  subst c
  have sym := (br_symmetry h one D).mp d
  obtain ⟨b,ib⟩ := sym.1 i
  have z := across_spine p (probe_bridge sym) ea ib da
  have na := probe_normal p anc sym ea
  have st := start_iff.mpr ((commute_presents z).mpr ⟨axial_normal z (.inl rfl) na,comm⟩)
  obtain ⟨j,k,t⟩ := br_plain.mpr ⟨b,st⟩
  exact ⟨j,k,(br_repeat_iff k t).mpr ((br_repeat_iff h one).mp rep)⟩

#print axioms br_realizes
#print axioms br_measure
#print axioms br_unit_iff
#print axioms br_symmetry
#print axioms br_paired
#print axioms br_repeat_iff
#print axioms br_unit_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
