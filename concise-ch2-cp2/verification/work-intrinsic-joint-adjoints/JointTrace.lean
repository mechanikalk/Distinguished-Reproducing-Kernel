import JointRelation
import JointPhase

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
variable {e f o : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn PolarCode Ordered Positive ScriptSign
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

local notation "V" => (Rc × Rc)
local notation "W" => (Rc × Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "mul" => polar_code_mul
local notation "add" => polar_code_add
local notation "neg" => polar_code_neg
local notation "star" => polar_code_star

variable {c : Bool}

/-- Start at the base, use its image q to compare the two mixed
    products and the two squares. Only spatial readings are taken. -/
def joint_trace (p : Spine Q e f o)
    (D T : (Sc × Sc × Sc) → (Sc × Sc × Sc) → Prop) :=
  let one := polar_code_one Q e
  let z := Z p
  ∃ q a b u v w j, D (one,z,z) q ∧ ¬ ordered_eq2 q.2 (z,z) ∧
    D q a ∧ T q b ∧ T a u ∧ D b v ∧ T b w ∧ D a j ∧
    ordered_eq2 u.2 v.2 ∧ ordered_eq2 w.2 (ordered_scale p (neg p one) j.2)

/-- Move the relational readings to the generators determined by
    the actual images of the base. No direction pairing is prescribed. -/
theorem joint_trace_phase (r : ReturnsAt K e f o) {D T : W → W → Prop}
    {v w : V} (hb : ∀ x a, D x a → ordered_eq3 a (ordered_boost r.spine v x))
    (hc : ∀ x a, T x a → ordered_eq3 a (ordered_compact r.spine w x))
    (read : joint_trace r.spine D T) :
    ¬ ordered_eq2 v (Z r.spine,Z r.spine) ∧
    ∃ a, ordered_phase r.spine a ∧ ordered_eq2 w (ordered_scale r.spine a v) := by
  let p := r.spine
  let z := Z p
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  have H := ordered_triple (Links K) e
  obtain ⟨q,a,b,l,s,t,j,bq,nq,qa,qb,al,bs,bt,aj,mix,sq⟩ := read
  have start := H.trans (hb _ _ bq) (joint_at_base r false v)
  have live := fun h => nq (P.trans start.2 h)
  refine ⟨live,(joint_phase r live z).mp ?_⟩
  have A := H.trans (hb _ _ qa) (ordered_B_congr p v start)
  have B := H.trans (hc _ _ qb) (ordered_C_congr p (P.refl w) start)
  have L := H.trans (hc _ _ al) (ordered_C_congr p (P.refl w) A)
  have S := H.trans (hb _ _ bs) (ordered_B_congr p v B)
  have J := H.trans (hb _ _ aj) (ordered_B_congr p v A)
  have U := H.trans (hc _ _ bt) (ordered_C_congr p (P.refl w) B)
  exact ⟨P.trans (P.symm L.2) (P.trans mix S.2),
    P.trans (P.symm U.2) (P.trans sq (ordered_scale_congr p (R.refl _) J.2))⟩

/-- Build the trace from the same phase, for any live velocity. -/
theorem joint_trace_build (r : ReturnsAt K e f o) {v : V} {a : Rc}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) (ph : ordered_phase r.spine a) :
    let p := r.spine
    let B := ordered_boost p v
    let C := ordered_compact p (ordered_scale p a v)
    joint_trace p (fun x y => y=B x) (fun x y => y=C x) := by
  intro p B C
  let q := B (E,Z p,Z p)
  have P := ordered_pair (Links K) e
  have word := ordered_words r ph (fun u => P.refl (ordered_scale p a u))
  have nz : ¬ ordered_eq2 q.2 (Z p,Z p) :=
    fun eq => live (P.trans (P.symm (joint_at_base r false v).2) eq)
  exact ⟨q,B q,C q,C (B q),B (C q),C (C q),B (B q),rfl,nz,rfl,rfl,rfl,rfl,rfl,rfl,
    (word.1 v v q).2,(word.2 v v q).2⟩

#print axioms joint_trace
#print axioms joint_trace_phase
#print axioms joint_trace_build
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
