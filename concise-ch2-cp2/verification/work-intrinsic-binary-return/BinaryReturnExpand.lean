import BinaryReturnFrame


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

/-- A successful arbitrary probe has a paired representative
    with the same hits on every input. -/
theorem br_pick (p : Spine L e f o) (one : rl_once L e o)
    (dil : Dilation L D) (old : ProbeHit L D x y) :
    ∃ M N, rl_pair L M N ∧ ∀ a b, ProbeHit L M a b ↔ ProbeHit L D a b := by
  obtain ⟨q,eq⟩ := dil.total e
  obtain ⟨_,_,pair,_⟩ := pair_value p x y
  have nq : ¬ Origin L q := fun z => z _ (links_swap ((probe_at pair dil eq).mp old))
  have rq := dil.ray eq
  obtain ⟨⟨M,N,m,mq⟩,_⟩ := (rl_one_hit one rq).resolve_left (fun bad => nq (bad.symm ▸ p.origin))
  refine ⟨M,N,m,?_⟩
  intro a b
  obtain ⟨_,_,ab,_⟩ := pair_value p a b
  exact (br_hits m).trans ((probe_at ab (br_dilate m) ⟨rq,q,mq,fun _ => Iff.rfl⟩).trans
    (probe_at ab dil eq).symm)

theorem br_all_probes (p : Spine L e f o) (one : rl_once L e o) :
    rl_seen L x y u v ↔ SameProbes L x y u v := by
  refine ⟨?_,br_seen⟩
  intro same D d
  constructor
  · intro h
    obtain ⟨M,N,m,q⟩ := br_pick p one d h
    exact (q _ _).mp ((same M N m).mp ((q _ _).mpr h))
  intro h
  obtain ⟨M,N,m,q⟩ := br_pick p one d h
  exact (q _ _).mp ((same M N m).mpr ((q _ _).mpr h))

theorem br_all_axes (p : Spine Q e f o) (x : X) : br_axis Q e x := by
  obtain ⟨a,ra,xa,_⟩ := pair_value p x e
  exact ⟨a,ra,(probe_equal p xa (p.unit_pair ra)).mpr rfl⟩

theorem br_shift (p : Spine L e f o) (one : rl_once L e o) (x y t : X) :
    br_entry L e f o x y t ↔ ShiftEntry L e f o x y t :=
  exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl
    (and_congr (br_all_probes p one) Iff.rfl)

theorem br_expand (p : Spine L e f o) (one : rl_once L e o) (x y z : X) :
    br_table L e f o x y z ↔ Evolve L e f o (br_stop L e f o) x y z := by
  have k : (∃ h t b, br_entry L e f o e e h ∧ br_stop L e f o t ∧
      br_entry L e f o x y b ∧ PencilTrack L e f o b h z t) ↔
      Evolve L e f o (br_stop L e f o) x y z :=
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr (br_shift p one _ _ _) (and_congr Iff.rfl
        (and_congr (br_shift p one _ _ _) (pencil_track p _ _ _ _)))
  exact ⟨fun h => k.mp h.2.2,fun h => ⟨br_all_axes p x,br_all_axes p y,k.mpr h⟩⟩

theorem br_change_of (r : ReturnsAt K e f o) : br_change L := by
  obtain ⟨D,m,ef,_⟩ := probe_exchange r.spine
  obtain ⟨t,_,et,_⟩ := (contacts r e (pair_self K e).aligned).resolve_left
    (fun bad => bad.2 (pair_self K e))
  obtain ⟨a,pa,ea⟩ := rn_raw_probe r.read (ob_all r) r.spine.origin r.1.2.2.1.1 et
  exact ⟨D,e,f,a,m,ef,ea,lr_cross_all r.spine.origin (rl_productive r.read (ob_all r))
    (pair_self K f).aligned pa⟩

#print axioms br_pick
#print axioms br_all_probes
#print axioms br_all_axes
#print axioms br_shift
#print axioms br_expand
#print axioms br_change_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
