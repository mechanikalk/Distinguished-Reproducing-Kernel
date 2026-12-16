import ReturnForcedFiniteTrial
import ReturnForcedTurn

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


variable {L : X → X → X → Prop} {S : X → Prop}

/-- An edge certifies that a literal evaluation was productive. Its
    output label identifies a constant row. -/
theorem fj_seed_live (w : Trial K e f o)
    (eq : L = SaturatedRead K e f (JointRead K e f o))
    (edge : Links L x y) : FullReply K L ∧ ∃ c a, ConstantRow L c a := by
  have hit : ∃ c a, ConstantRow L c a := edge.elim
    (fun ⟨z,t,_,r⟩ => ⟨z,t,r⟩) (fun ⟨z,t,_,r⟩ => ⟨z,t,r⟩)
  obtain ⟨c,a,row⟩ := hit
  obtain ⟨u,v,_,_,read⟩ := (show SaturatedRead K e f (JointRead K e f o) c e a from eq ▸ row e)
  exact ⟨⟨e,f,o,w,⟨u,v,a,read⟩,eq⟩,c,a,row⟩

/-- A nonempty incidence, its exact reproduction and finite coverage
    of the answers to just one origin comparison. The experiment does
    not specify a unit reading or an inclusion of the old table. -/
def fj_cell (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop) :=
  (∃ x y, Q x y) ∧
  (∃ f, Trial (kp_seed Q e o) e f o ∧
    L = SaturatedRead (kp_seed Q e o) e f (JointRead (kp_seed Q e o) e f o)) ∧
  Equivalent Q (Links L) ∧
  ∃ s S, Batch S ∧ ∀ z, L o s z → ∃ t, S t ∧ SameRow Q z t

theorem fj_answers (h : fj_cell Q e o L) :
    kp_answer Q e o L ∧ dg_base Q e o ∧ WholeComparison L ∧
      (∀ a, dg_uniform L a ↔ a=e) ∧
      Agree L (Dual Q e true) ∧ Agree (sh_table L) (Dual Q e false) := by
  obtain ⟨⟨x,y,xy⟩,⟨f,w,r⟩,v,s,S,fs,cover⟩ := h
  obtain ⟨full,c,a,row⟩ := fj_seed_live w r ((v x y).mp xy)
  have k := kp_automatic full v row
  have d := fj_finite k s fs cover
  obtain ⟨_,whole,un,neg⟩ := kp_every_accepted d full
  exact ⟨k,d,whole,un,kp_every d full,neg⟩

theorem fj_witness (h : kp_answer Q e o L) (wh : WholeComparison L) :
    ∃ f, ReturnsAt L e f o := by
  obtain ⟨a,f,c,r⟩ := comparison_one.mp wh
  have row : ConstantRow L o e := fun y => h.2.1 _ _ _ (.inr ⟨rfl,rfl⟩)
  obtain ⟨oc,ea⟩ := (datum_sound r.datum).constant _ row
  subst c a
  exact ⟨f,r⟩

theorem fj_cell_back (h : kp_answer Q e o L) (wh : WholeComparison L) : fj_cell Q e o L := by
  obtain ⟨f,r⟩ := fj_witness h wh
  have v := kp_seen h
  obtain ⟨t,_,ht,_⟩ := (contacts r e (pair_self L e).aligned).resolve_left
    (fun bad => bad.2 (pair_self L e))
  refine ⟨⟨_,_,(v _ _).mpr ht⟩,?_,v,o,_,Release.single e,?_⟩
  · obtain ⟨a,j,c,w,_,u⟩ := h.1
    obtain ⟨rfl,rfl⟩ := kp_mark w
    exact ⟨j,w,u⟩
  intro z oz
  have oe := h.2.1 o o e (.inr ⟨rfl,rfl⟩)
  exact ⟨z,datum_functional r.datum _ _ _ _ oz oe,fun _ => Iff.rfl⟩

theorem fj_cell_iff : fj_cell Q e o L ↔ kp_answer Q e o L ∧ WholeComparison L :=
  ⟨fun h => ⟨(fj_answers h).1,(fj_answers h).2.2.1⟩,
    fun h => fj_cell_back h.1 h.2⟩

theorem fj_star_iff : po_keep Q e o L ↔ fj_cell Q e o L ∧ cl_star L e := by
  constructor
  · rintro ⟨h,a,grow⟩
    have whole := (kp_every_accepted (po_consistency h a) h.1).2.1
    obtain ⟨_,r⟩ := fj_witness h whole
    exact ⟨fj_cell_back h whole,(cl_star_iff r r.spine.unit).mpr ((cl_finite_iff r).mpr grow)⟩
  rintro ⟨h,star⟩
  obtain ⟨k,w⟩ := fj_cell_iff.mp h
  obtain ⟨_,r⟩ := fj_witness k w
  exact fj_keep k ((cl_finite_iff r).mp ((cl_star_iff r r.spine.unit).mp star))

#print axioms fj_seed_live
#print axioms fj_cell
#print axioms fj_answers
#print axioms fj_witness
#print axioms fj_cell_back
#print axioms fj_cell_iff
#print axioms fj_star_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
