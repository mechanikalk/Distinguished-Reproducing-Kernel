import ReturnContactPure
import ReturnContactEntry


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

local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq
local notation "Vec" => (Rc × Rc)
local notation "Vec3" => (Rc × Rc × Rc)
local notation "Zc" => polar_code_zero
local notation "Ec" => polar_code_one (Links K) e
local notation "ng" => polar_code_neg
local notation "Sc" => polar_code_carrier Q e
local notation "Wc" => (Sc × Sc × Sc)


/-- In any direction and at any input where that direction can be
    detected, one opposite-square reading is equivalent to existence
    of the two live relations passing the joint product trace. -/
theorem ct_probe_at (r : ReturnsAt K e f o) {v : Vec} {x : Vec3}
    (nx : ¬ eqc (ordered_h r.spine x.2 v) (Zc r.spine)) :
    (∃ w, ct_probe r.spine v w x) ↔ ct_pair r.spine := by
  have phase := (ordered_cycle_iff r).trans (ordered_phase_iff r)
  constructor
  · rintro ⟨w,obs⟩
    obtain ⟨a,ph,_⟩ := ct_extract r nx obs
    exact (ct_cycle r).mp (phase.mpr ⟨a,ph⟩)
  intro pair
  obtain ⟨a,ph⟩ := phase.mp ((ct_cycle r).mpr pair)
  let d := ordered_scale r.spine a
  have law := ordered_words r (d:=d) ph (fun _ => (ordered_pair (Links K) e).refl _)
  exact ⟨d v,((mi_pure r law v).1 x).2.2⟩

theorem ct_measure (r : ReturnsAt K e f o) {v : Vec} {x : Vec3}
    (nx : ¬ eqc (ordered_h r.spine x.2 v) (Zc r.spine)) :
    ct_input (Links K) e o ↔ (∀ y, ∃ z, Temperature.Response K e f y 3 2 z) ∧
      ∃ w, ct_probe r.spine v w x :=
  (ct_balance r).trans (and_congr Iff.rfl (ct_probe_at r nx).symm)

/-- One choice works across all locations and directions. This
    direction of the implication needs no detectability assumption. -/
theorem ct_everywhere (r : ReturnsAt K e f o) (pair : ct_pair r.spine) :
    ∃ a, ordered_phase r.spine a ∧
      ∀ (v : Vec) (x : Vec3), ct_probe r.spine v (ordered_scale r.spine a v) x := by
  obtain ⟨a,ph⟩ := ((ordered_cycle_iff r).trans (ordered_phase_iff r)).mp
    ((ct_cycle r).mpr pair)
  have law := ordered_words r (d:=ordered_scale r.spine a) ph
    (fun _ => (ordered_pair (Links K) e).refl _)
  exact ⟨a,ph,fun v x => ((mi_pure r law v).1 x).2.2⟩

/-- A zero spatial comparison makes the reading hold for every w.
    This is the blind case of the measurement. -/
theorem ct_blind (r : ReturnsAt K e f o) {v : Vec} {x : Vec3}
    (z : eqc (ordered_h r.spine x.2 v) (Zc r.spine)) (w : Vec) :
    ct_probe r.spine v w x := by
  let p := r.spine
  let n := ordered_h p x.2 v
  have P := ordered_pair (Links K) e
  have R := polar_code_equivalence (Links K) e
  have vanish (u : Vec) : eqc (ordered_h p (ordered_scale p n u) v) (Zc p) :=
    R.trans (ordered_h_linear r n u v).1
      (R.trans (polar_code_prod p z (R.refl _)) (joint_mul_zero p _).2)
  have silent (u : Vec) : ordered_eq2
      (ordered_scale p (ordered_h p (ordered_scale p n u) v) u) (Zc p,Zc p) :=
    P.trans (ordered_scale_congr p (vanish u) (P.refl u))
      ⟨(joint_mul_zero p _).2,(joint_mul_zero p _).2⟩
  exact P.trans (mi_word_square r w v x).2 (P.trans (silent w)
    (P.symm (P.trans (ordered_scale_congr p (R.refl (ng p Ec)) (silent v))
      ⟨(joint_mul_zero p _).1,(joint_mul_zero p _).1⟩)))

#print axioms ct_probe_at
#print axioms ct_measure
#print axioms ct_everywhere
#print axioms ct_blind
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
