import ReturnBareCycle
import ReturnBareExchange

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
/-- The preimage of the named origin must lie on the reference axis.
    This is obtained before using any unit or recurrence law. -/
theorem ls_incoming (base : cpx_base Q e o M) (ko : M k o) :
    Radial Q e k ∧ k≠o := by
  obtain ⟨_,step,f,D,q,d,r,turn⟩ := pmx_restore base
  have z := (ent_facts base).1
  have ke := (step.2.2 _ _ ko).resolve_right (fun ⟨t,_,ot⟩ => z t ot)
  exact ⟨rcl_pin base step q d r turn ko ke (fun t _ => z t),
    fun eq => z _ (eq ▸ ke)⟩

/-- A motion reaching an incoming point must take it back to the
    unit. This is a statement about the actual names. -/
theorem ls_reverse (base : cpx_base Q e o M) (rec : rg_recur Q M)
    (ko : M k o) (m : pmv_pair Q H J) (ek : H e k) : H k e := by
  obtain ⟨G,p,eg⟩ := (ws_motion_all base).mp ((ws_motion_iff base).mpr rec) k ko
  have ge := ws_motion_reverse base ko p eg
  obtain ⟨t,kt⟩ := m.1.1 k
  have row := ls_faithful base ((cpx_pairs base).1 _ _ p)
    ((cpx_pairs base).1 _ _ m) eg ek (fun _ => Iff.rfl) ge kt
  obtain ⟨_,ne,axis,_⟩ := ent_facts base
  have eq := ((axis _ (.inl rfl)).resolve_left ne).2 t row
  exact eq ▸ kt

/-- The calibration is precisely a closed four-step walk using
    a square root that already reaches the incoming point. -/
theorem ls_period_iff (base : cpx_base Q e o M)
    (ko : M k o) (m : pmv_pair Q H J) (ei : H e i) (ik : H i k) :
    rg_recur Q M ↔ Chain H H k e :=
  ⟨fun r => ls_reverse base r ko (pmv_join m m) ⟨i,ei,ik⟩,
    fun ke => (ws_motion_iff base).mp ((ws_exchange_iff base).mp
      ⟨k,_,_,ko,pmv_join m m,⟨i,ei,ik⟩,ke⟩)⟩

theorem ls_period_all (base : cpx_base Q e o M)
    (m : pmv_pair Q H J) (ei : H e i) (ik : H i k)
    (ke : Chain H H k e) (xy : H x y) (yu : H y u) (uv : H u v) (vz : H v z) :
    SameRow Q z x :=
  ws_motion_square base (pmv_join m m) ⟨i,ei,ik⟩ ke ⟨y,xy,yu⟩ ⟨v,uv,vz⟩

/-- Closing at the reference and closing at every row are equivalent. -/
theorem ls_period_rows (base : cpx_base Q e o M)
    (ko : M k o) (m : pmv_pair Q H J) (ei : H e i) (ik : H i k) :
    rg_recur Q M ↔ ∀ x y u v z, H x y → H y u → H u v → H v z → SameRow Q z x := by
  constructor
  · intro rec _ _ _ _ _ xy yu uv vz
    exact ls_period_all base m ei ik ((ls_period_iff base ko m ei ik).mp rec) xy yu uv vz
  intro all
  obtain ⟨u,ku⟩ := m.1.1 k
  obtain ⟨v,uv⟩ := m.1.1 u
  have row := all _ _ _ _ _ ei ik ku uv
  obtain ⟨_,ne,axis,_⟩ := ent_facts base
  have eq := ((axis _ (.inl rfl)).resolve_left ne).2 v (fun t => (row t).symm)
  exact (ls_period_iff base ko m ei ik).mpr ⟨u,ku,eq ▸ uv⟩

#print axioms ls_incoming
#print axioms ls_reverse
#print axioms ls_period_iff
#print axioms ls_period_all
#print axioms ls_period_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
